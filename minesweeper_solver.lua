-- Matcha LuaVM Minesweeper Solver (Full CSP Solver, Minimal Dot Overlay)
-- Press [H] to toggle on/off.
-- Solver:
--   * Constraint Satisfaction Problem (CSP) engine:
--       1. Arc-consistency / unit propagation + pairwise linear constraint reduction
--       2. Union-Find (DSU) constraint partitioning (no BFS)
--       3. MRV-ordered (most-constrained-first) backtracking with forward checking
--          & global mine-count pruning
-- Visuals:
--   * Red dot    = Deduced mine (bomb)
--   * Green dot  = Deduced safe (not bomb)
--   * Yellow dot = Uncertain frontier tile (unknown)
--   * Blank / revealed / untouched interior tiles are not marked.

local Workspace = game:GetService("Workspace")
local Players = game:GetService("Players")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local RunService = game:GetService("RunService")

local LocalPlayer = Players.LocalPlayer

--------------------------------------------------------------------------------
-- Constants
--------------------------------------------------------------------------------
local TOGGLE_KEY      = 0x48 -- H key
local SCAN_WAIT       = 0.01 -- 100 Hz responsive loop
local BG_SLICE_SIZE   = 40   -- far interior tiles checked per tick
local LOCAL_RADIUS_SQ = 38 * 38
local RECHECK_BOARD_S = 0.25 -- fast round-reset / new-board detection
local CSP_MAX_VARS    = 20   -- MRV + forward checking handles up to 20-var components fast
local CSP_MAX_NODES   = 8000
local MAX_DRAW        = 120
local MAX_DIST_SQ     = 110 * 110
local DOT_RADIUS      = 5

local COL_MINE        = Color3.fromRGB(255, 65, 65)
local COL_SAFE        = Color3.fromRGB(65, 240, 110)
local COL_UNKNOWN     = Color3.fromRGB(255, 215, 60)

local NEIGHBOR_OFFSETS = {
    {-1, -1}, {0, -1}, {1, -1},
    {-1,  0},          {1,  0},
    {-1,  1}, {0,  1}, {1,  1},
}

local function keyOf(gx, gz)
    return gx * 10000 + gz
end

--------------------------------------------------------------------------------
-- State
--------------------------------------------------------------------------------
local enabled = true
local hWasDown = false

local board = nil
local renderItems = {}
local lastBoardCheck = 0
local lastProgress = 0
local bgCursor = 1

--------------------------------------------------------------------------------
-- Pre-allocated Dot Pool (1 Circle per tile)
--------------------------------------------------------------------------------
local dots = {}
for i = 1, MAX_DRAW do
    local d = Drawing.new("Circle")
    pcall(function()
        d.Radius = DOT_RADIUS
        d.NumSides = 16
        d.Filled = true
        d.Transparency = 1
        d.ZIndex = 3
        d.Visible = false
    end)
    dots[i] = d
end

local function hideAll()
    for i = 1, MAX_DRAW do
        dots[i].Visible = false
    end
end

local function clearBoard()
    board = nil
    renderItems = {}
    lastProgress = 0
    bgCursor = 1
end

--------------------------------------------------------------------------------
-- Board Cache Builder (Waits for full spawn, runs ONCE per round)
--------------------------------------------------------------------------------
local function getPartsFolder()
    local flag = Workspace:FindFirstChild("Flag")
    return flag and flag:FindFirstChild("Parts")
end

local function getGameInfo()
    local info = ReplicatedStorage:FindFirstChild("Info")
    if not info then
        return true, 0, 0
    end
    local gr = info:FindFirstChild("GameRunning")
    local running = (not gr) or (gr.Value == true)

    local progVal = info:FindFirstChild("Progress")
    local progress = progVal and (tonumber(progVal.Value) or 0) or 0

    local totalMines = 0
    local mv = info:FindFirstChild("Mines")
    if mv and not mv:FindFirstChild("Tiles") then
        totalMines = tonumber(mv.Value) or 0
    end

    return running, progress, totalMines
end

local function readTileClue(part)
    local ng = part:FindFirstChild("NumberGui")
    if not ng then
        return false, -1
    end
    local lbl = ng:FindFirstChild("TextLabel") or ng:FindFirstChildOfClass("TextLabel")
    local txt = lbl and lbl.Text or ""
    if txt == "" then
        return true, 0
    end
    local n = tonumber(txt)
    if n and n >= 1 and n <= 8 then
        return true, n
    end
    return false, -1
end

local function buildBoard()
    local partsFolder = getPartsFolder()
    if not partsFolder then return nil end

    local children = partsFolder:GetChildren()
    local count = #children
    if count == 0 then return nil end

    local stableTries = 0
    while stableTries < 15 do
        task.wait(0.05)
        partsFolder = getPartsFolder()
        if not partsFolder then return nil end
        children = partsFolder:GetChildren()
        local newCount = #children
        if newCount > 0 and newCount == count then
            break
        end
        count = newCount
        stableTries = stableTries + 1
    end

    if count == 0 then return nil end

    local raw = {}
    local minX, minZ = math.huge, math.huge
    local tileSize = 5

    for i = 1, count do
        local p = children[i]
        if p and p:IsA("BasePart") then
            local pos = p.Position
            local sz = p.Size
            if sz.X > 0.5 then tileSize = sz.X end
            if pos.X < minX then minX = pos.X end
            if pos.Z < minZ then minZ = pos.Z end
            raw[#raw + 1] = { part = p, pos = pos, size = sz, col = p.Color }
        end
    end

    if #raw == 0 then return nil end

    local cells = {}
    local list = {}
    local unrevealed = {}
    local frontier = {}
    local inFrontier = {}
    local sampleRevealed = nil

    for i = 1, #raw do
        local r = raw[i]
        local p = r.part
        local pos = r.pos
        local sz = r.size
        local col = r.col
        local gx = math.floor((pos.X - minX) / tileSize + 0.5)
        local gz = math.floor((pos.Z - minZ) / tileSize + 0.5)
        local k = keyOf(gx, gz)

        local revealed, number = readTileClue(p)
        local topY = pos.Y + sz.Y * 0.5 + 0.1

        local cell = {
            key = k,
            gx = gx,
            gz = gz,
            part = p,
            px = pos.X,
            pz = pos.Z,
            origR = col.R,
            origG = col.G,
            origB = col.B,
            topCenter = Vector3.new(pos.X, topY, pos.Z),
            revealed = revealed,
            number = number,
            knownMine = false,
            knownSafe = false,
            unrevIdx = 0,
            neighbors = {},
        }
        cells[k] = cell
        list[#list + 1] = cell
        if revealed then
            if not sampleRevealed then sampleRevealed = cell end
        else
            local ui = #unrevealed + 1
            unrevealed[ui] = cell
            cell.unrevIdx = ui
        end
    end

    for i = 1, #list do
        local c = list[i]
        local nb = c.neighbors
        for j = 1, 8 do
            local o = NEIGHBOR_OFFSETS[j]
            local other = cells[keyOf(c.gx + o[1], c.gz + o[2])]
            if other then nb[#nb + 1] = other end
        end
    end

    for i = 1, #list do
        local c = list[i]
        if c.revealed then
            local nb = c.neighbors
            for j = 1, #nb do
                local n = nb[j]
                if not n.revealed and not inFrontier[n] then
                    inFrontier[n] = true
                    frontier[#frontier + 1] = n
                end
            end
        end
    end

    local _, progress, totalMines = getGameInfo()
    lastProgress = progress
    bgCursor = 1

    return {
        partsFolder = partsFolder,
        samplePart = raw[1].part,
        sampleRevealed = sampleRevealed,
        count = count,
        cells = cells,
        list = list,
        unrevealed = unrevealed,
        frontier = frontier,
        inFrontier = inFrontier,
        totalMines = totalMines,
    }
end

--------------------------------------------------------------------------------
-- Fast Color-Diff + Direct DFS Flood-Fill Scanner (No BFS)
--------------------------------------------------------------------------------
local function removeUnrevealed(b, c)
    local idx = c.unrevIdx
    if idx <= 0 then return end
    local unrev = b.unrevealed
    local last = #unrev
    if idx ~= last then
        local moved = unrev[last]
        unrev[idx] = moved
        moved.unrevIdx = idx
    end
    unrev[last] = nil
    c.unrevIdx = 0
end

-- Returns: 0 = unchanged, 1 = revealed, -1 = destroyed/invalid
local function checkCellReveal(b, c, dfsStack, seen)
    if c.revealed then return 0 end
    local part = c.part
    local ok, col = pcall(function() return part.Color end)
    if not ok or not col then
        return -1
    end
    if col.R == c.origR and col.G == c.origG and col.B == c.origB then
        return 0
    end

    local ok2, revealed, number = pcall(readTileClue, part)
    if not ok2 then
        return -1
    end
    if not revealed then
        return 0
    end

    c.revealed = true
    c.number = number
    c.knownMine = false
    c.knownSafe = false
    if not b.sampleRevealed then
        b.sampleRevealed = c
    end
    removeUnrevealed(b, c)

    local nb = c.neighbors
    for j = 1, #nb do
        local n = nb[j]
        if not n.revealed then
            if not b.inFrontier[n] then
                b.inFrontier[n] = true
                b.frontier[#b.frontier + 1] = n
            end
            if not seen[n] then
                seen[n] = true
                dfsStack[#dfsStack + 1] = n
            end
        end
    end
    return 1
end

local function scanFast(b, hrpPos)
    local changed = false
    local dfsStack = {}
    local seen = {}

    -- 1. Active frontier
    local front = b.frontier
    local i = 1
    while i <= #front do
        local c = front[i]
        if c.revealed then
            b.inFrontier[c] = nil
            front[i] = front[#front]
            front[#front] = nil
        else
            local st = checkCellReveal(b, c, dfsStack, seen)
            if st == -1 then return false, true end
            if st == 1 then
                changed = true
                b.inFrontier[c] = nil
                front[i] = front[#front]
                front[#front] = nil
            else
                i = i + 1
            end
        end
    end

    -- 2. Tiles near LocalPlayer
    local unrev = b.unrevealed
    if hrpPos then
        local px, pz = hrpPos.X, hrpPos.Z
        local idx = 1
        while idx <= #unrev do
            local c = unrev[idx]
            local dx = c.px - px
            local dz = c.pz - pz
            if (dx * dx + dz * dz) <= LOCAL_RADIUS_SQ then
                local st = checkCellReveal(b, c, dfsStack, seen)
                if st == -1 then return false, true end
                if st == 1 then
                    changed = true
                else
                    idx = idx + 1
                end
            else
                idx = idx + 1
            end
        end
    end

    -- 3. Rolling background slice for far-away islands
    local totalUnrev = #unrev
    if totalUnrev > 0 then
        local steps = math.min(BG_SLICE_SIZE, totalUnrev)
        for _ = 1, steps do
            if #unrev == 0 then break end
            if bgCursor > #unrev then bgCursor = 1 end
            local c = unrev[bgCursor]
            local st = checkCellReveal(b, c, dfsStack, seen)
            if st == -1 then return false, true end
            if st == 1 then
                changed = true
            else
                bgCursor = bgCursor + 1
            end
        end
    end

    -- 4. Iterative DFS expansion for any flood-fill patch that just opened
    while #dfsStack > 0 do
        local c = dfsStack[#dfsStack]
        dfsStack[#dfsStack] = nil
        if not c.revealed then
            local st = checkCellReveal(b, c, dfsStack, seen)
            if st == -1 then return false, true end
            if st == 1 then
                changed = true
            end
        end
    end

    return changed, false
end

--------------------------------------------------------------------------------
-- Full CSP Solver:
--   1. Unit Propagation + Coupled Constraint Reduction (Arc Consistency)
--   2. Union-Find (DSU) Independent Subproblem Partitioning
--   3. MRV-Ordered Forward-Checking Backtracking CSP + Global Mine-Count Pruning
--------------------------------------------------------------------------------
local function solveCSP(b)
    local list = b.list
    local unrev = b.unrevealed

    -- Build active linear constraints: sum(cells) == need
    local function buildConstraints()
        local constraints = {}
        for i = 1, #list do
            local c = list[i]
            if c.revealed and c.number > 0 then
                local unk = {}
                local minesFound = 0
                local nb = c.neighbors
                for j = 1, #nb do
                    local n = nb[j]
                    if not n.revealed then
                        if n.knownMine then
                            minesFound = minesFound + 1
                        elseif not n.knownSafe then
                            unk[#unk + 1] = n
                        end
                    end
                end
                local need = c.number - minesFound
                if #unk > 0 and need >= 0 and need <= #unk then
                    constraints[#constraints + 1] = { cells = unk, need = need }
                end
            end
        end
        return constraints
    end

    -- Global mine-count constraint propagation
    local function propagateGlobal()
        if b.totalMines <= 0 then return false end
        local knownMines = 0
        local remUnknown = {}
        for i = 1, #unrev do
            local c = unrev[i]
            if c.knownMine then
                knownMines = knownMines + 1
            elseif not c.knownSafe then
                remUnknown[#remUnknown + 1] = c
            end
        end
        local remMines = b.totalMines - knownMines
        if #remUnknown > 0 then
            if remMines == 0 then
                for i = 1, #remUnknown do remUnknown[i].knownSafe = true end
                return true
            elseif remMines == #remUnknown then
                for i = 1, #remUnknown do remUnknown[i].knownMine = true end
                return true
            end
        end
        return false
    end

    -- Arc consistency: unit propagation + subset/overlap constraint reduction
    local function propagateConstraints()
        local anyChanged = false
        local changed = true
        while changed do
            changed = false
            local constraints = buildConstraints()

            -- Unit propagation (need == 0 or need == #cells)
            for i = 1, #constraints do
                local con = constraints[i]
                local cs = con.cells
                if con.need == 0 then
                    for j = 1, #cs do cs[j].knownSafe = true end
                    changed = true
                    anyChanged = true
                elseif con.need == #cs then
                    for j = 1, #cs do cs[j].knownMine = true end
                    changed = true
                    anyChanged = true
                end
            end

            -- Pairwise constraint subtraction / overlap bounds
            if not changed and #constraints > 1 then
                local varToCons = {}
                for ci = 1, #constraints do
                    local cs = constraints[ci].cells
                    local set = {}
                    for j = 1, #cs do
                        local u = cs[j]
                        set[u] = true
                        local arr = varToCons[u]
                        if not arr then arr = {}; varToCons[u] = arr end
                        arr[#arr + 1] = ci
                    end
                    constraints[ci].set = set
                end

                local checkedPairs = {}
                for ci = 1, #constraints do
                    local A = constraints[ci]
                    local aCells = A.cells
                    for j = 1, #aCells do
                        local shared = varToCons[aCells[j]]
                        for k = 1, #shared do
                            local cj = shared[k]
                            if cj > ci then
                                local pk = ci * 100000 + cj
                                if not checkedPairs[pk] then
                                    checkedPairs[pk] = true
                                    local B = constraints[cj]
                                    local onlyA, onlyB = {}, {}
                                    local aSet, bSet = A.set, B.set
                                    for m = 1, #aCells do
                                        local u = aCells[m]
                                        if not bSet[u] then onlyA[#onlyA + 1] = u end
                                    end
                                    local bCells = B.cells
                                    for m = 1, #bCells do
                                        local u = bCells[m]
                                        if not aSet[u] then onlyB[#onlyB + 1] = u end
                                    end
                                    local diff = A.need - B.need
                                    if diff == #onlyA and (#onlyA > 0 or #onlyB > 0) then
                                        for m = 1, #onlyA do onlyA[m].knownMine = true end
                                        for m = 1, #onlyB do onlyB[m].knownSafe = true end
                                        changed = true
                                        anyChanged = true
                                    elseif -diff == #onlyB and (#onlyA > 0 or #onlyB > 0) then
                                        for m = 1, #onlyB do onlyB[m].knownMine = true end
                                        for m = 1, #onlyA do onlyA[m].knownSafe = true end
                                        changed = true
                                        anyChanged = true
                                    end
                                end
                            end
                        end
                    end
                end
            end

            if not changed and propagateGlobal() then
                changed = true
                anyChanged = true
            end
        end
        return anyChanged
    end

    propagateConstraints()

    -- Union-Find (DSU) + MRV Forward-Checking CSP Backtracking
    for _ = 1, 3 do
        local constraints = buildConstraints()
        local nCons = #constraints
        if nCons == 0 then break end

        -- Collect unique frontier variables
        local varList = {}
        local varId = {}
        for ci = 1, nCons do
            local cs = constraints[ci].cells
            for j = 1, #cs do
                local u = cs[j]
                if not varId[u] then
                    local id = #varList + 1
                    varId[u] = id
                    varList[id] = u
                end
            end
        end

        local nAllVars = #varList
        -- Disjoint Set Union (Union-Find) to partition independent CSP subproblems
        local parent = {}
        for i = 1, nAllVars do parent[i] = i end

        local function find(x)
            while parent[x] ~= x do
                parent[x] = parent[parent[x]]
                x = parent[x]
            end
            return x
        end

        local function union(a, b2)
            local ra, rb = find(a), find(b2)
            if ra ~= rb then parent[ra] = rb end
        end

        for ci = 1, nCons do
            local cs = constraints[ci].cells
            local firstId = varId[cs[1]]
            for j = 2, #cs do
                union(firstId, varId[cs[j]])
            end
        end

        -- Group variables and constraints by DSU root
        local compVars = {}
        local compCons = {}
        for i = 1, nAllVars do
            local r = find(i)
            local cv = compVars[r]
            if not cv then cv = {}; compVars[r] = cv end
            cv[#cv + 1] = varList[i]
        end
        for ci = 1, nCons do
            local r = find(varId[constraints[ci].cells[1]])
            local cc = compCons[r]
            if not cc then cc = {}; compCons[r] = cc end
            cc[#cc + 1] = constraints[ci]
        end

        local knownMinesTotal = 0
        for i = 1, #unrev do
            if unrev[i].knownMine then knownMinesTotal = knownMinesTotal + 1 end
        end
        local remMinesGlobal = (b.totalMines > 0) and math.max(0, b.totalMines - knownMinesTotal) or 9999

        local cspFound = false

        for root, cellsInComp in pairs(compVars) do
            local nVars = #cellsInComp
            local consInComp = compCons[root]

            if nVars >= 2 and nVars <= CSP_MAX_VARS and consInComp then
                -- Compute constraint degree per variable for MRV (most-constrained-first) ordering
                local degree = {}
                for i = 1, nVars do degree[cellsInComp[i]] = 0 end
                for ci = 1, #consInComp do
                    local cs = consInComp[ci].cells
                    for j = 1, #cs do
                        local u = cs[j]
                        degree[u] = (degree[u] or 0) + 1
                    end
                end
                table.sort(cellsInComp, function(a, b2)
                    return (degree[a] or 0) > (degree[b2] or 0)
                end)

                local localVarIdx = {}
                for i = 1, nVars do localVarIdx[cellsInComp[i]] = i end

                local localCons = {}
                local varToLocalCons = {}
                for i = 1, nVars do varToLocalCons[i] = {} end

                for ci = 1, #consInComp do
                    local c = consInComp[ci]
                    localCons[ci] = {
                        need = c.need,
                        assignedMines = 0,
                        unassigned = #c.cells,
                    }
                    for j = 1, #c.cells do
                        local vi = localVarIdx[c.cells[j]]
                        local arr = varToLocalCons[vi]
                        arr[#arr + 1] = ci
                    end
                end

                local assignment = {}
                local seenSafe = {}
                local seenMine = {}
                local totalSolutions = 0
                local nodeVisits = 0
                local aborted = false

                local function backtrack(idx, minesUsed)
                    if aborted then return end
                    nodeVisits = nodeVisits + 1
                    if nodeVisits > CSP_MAX_NODES then
                        aborted = true
                        return
                    end

                    if idx > nVars then
                        totalSolutions = totalSolutions + 1
                        for i = 1, nVars do
                            if assignment[i] == 1 then
                                seenMine[i] = true
                            else
                                seenSafe[i] = true
                            end
                        end
                        return
                    end

                    local cList = varToLocalCons[idx]
                    local cLen = #cList

                    for val = 0, 1 do
                        if minesUsed + val <= remMinesGlobal then
                            -- Forward-checking domain consistency
                            local ok = true
                            for j = 1, cLen do
                                local lc = localCons[cList[j]]
                                local nm = lc.assignedMines + val
                                local nu = lc.unassigned - 1
                                if nm > lc.need or (nm + nu) < lc.need then
                                    ok = false
                                    break
                                end
                            end

                            if ok then
                                assignment[idx] = val
                                for j = 1, cLen do
                                    local lc = localCons[cList[j]]
                                    lc.assignedMines = lc.assignedMines + val
                                    lc.unassigned = lc.unassigned - 1
                                end

                                backtrack(idx + 1, minesUsed + val)

                                for j = 1, cLen do
                                    local lc = localCons[cList[j]]
                                    lc.assignedMines = lc.assignedMines - val
                                    lc.unassigned = lc.unassigned + 1
                                end
                            end
                        end
                    end
                end

                backtrack(1, 0)

                if not aborted and totalSolutions > 0 then
                    for i = 1, nVars do
                        local cell = cellsInComp[i]
                        if seenSafe[i] and not seenMine[i] then
                            cell.knownSafe = true
                            cspFound = true
                        elseif seenMine[i] and not seenSafe[i] then
                            cell.knownMine = true
                            cspFound = true
                        end
                    end
                end
            end
        end

        if cspFound then
            propagateConstraints()
        else
            break
        end
    end

    -- Collect dot items: Red = mine, Green = safe, Yellow = uncertain frontier (unknown)
    local uncertainFrontier = {}
    local remConstraints = buildConstraints()
    for i = 1, #remConstraints do
        local cs = remConstraints[i].cells
        for j = 1, #cs do
            uncertainFrontier[cs[j]] = true
        end
    end

    local items = {}
    for i = 1, #unrev do
        local c = unrev[i]
        if c.knownMine then
            items[#items + 1] = { cell = c, col = COL_MINE, prio = 0 }
        elseif c.knownSafe then
            items[#items + 1] = { cell = c, col = COL_SAFE, prio = 0 }
        elseif uncertainFrontier[c] then
            items[#items + 1] = { cell = c, col = COL_UNKNOWN, prio = 500 }
        end
    end

    renderItems = items
end

--------------------------------------------------------------------------------
-- Board Validity Check (Catches destroyed parts, reused parts, & new rounds)
--------------------------------------------------------------------------------
local function isBoardStale(b, progress)
    if not b then return true end
    local pf = getPartsFolder()
    if not pf or pf ~= b.partsFolder then
        return true
    end
    if not b.samplePart or b.samplePart.Parent ~= pf then
        return true
    end
    if progress < lastProgress - 0.005 then
        return true
    end
    local curCount = #pf:GetChildren()
    if curCount ~= b.count then
        return true
    end
    if b.sampleRevealed then
        local sp = b.sampleRevealed.part
        if sp.Parent ~= pf or not sp:FindFirstChild("NumberGui") then
            return true
        end
    end
    return false
end

--------------------------------------------------------------------------------
-- 100 Hz Instant Delta Loop (pcall-protected)
--------------------------------------------------------------------------------
task.spawn(function()
    while true do
        pcall(function()
            if not enabled then return end

            local now = tick()
            local gameRunning, progress, totalMines = getGameInfo()

            if not gameRunning then
                if board ~= nil then
                    clearBoard()
                end
                return
            end

            local needRebuild = (board == nil)

            if not needRebuild and (now - lastBoardCheck) >= RECHECK_BOARD_S then
                lastBoardCheck = now
                if isBoardStale(board, progress) then
                    needRebuild = true
                else
                    lastProgress = progress
                    board.totalMines = totalMines
                end
            end

            if needRebuild then
                clearBoard()
                board = buildBoard()
                lastBoardCheck = tick()
                if board then
                    solveCSP(board)
                end
            elseif board then
                local char = LocalPlayer and LocalPlayer.Character
                local hrp = char and char:FindFirstChild("HumanoidRootPart")
                local hrpPos = hrp and hrp.Position
                local changed, broken = scanFast(board, hrpPos)
                if broken then
                    clearBoard()
                elseif changed then
                    solveCSP(board)
                end
            end
        end)
        task.wait(SCAN_WAIT)
    end
end)

--------------------------------------------------------------------------------
-- Render Loop (H-Key Toggle + Plain Dots Only, pcall-protected)
--------------------------------------------------------------------------------
RunService.RenderStepped:Connect(function()
    pcall(function()
        local hDown = isrbxactive() and iskeypressed(TOGGLE_KEY)
        if hDown and not hWasDown then
            enabled = not enabled
            if not enabled then
                hideAll()
            end
            notify("Minesweeper: " .. (enabled and "ON" or "OFF"), "Minesweeper", 1.5)
        end
        hWasDown = hDown

        if not enabled then return end

        local items = renderItems
        local nItems = #items
        if nItems == 0 then
            hideAll()
            return
        end

        local cam = Workspace.CurrentCamera
        local char = LocalPlayer and LocalPlayer.Character
        local hrp = char and char:FindFirstChild("HumanoidRootPart")
        local refPos = (hrp and hrp.Position) or (cam and cam.Position) or Vector3.zero
        local rx, rz = refPos.X, refPos.Z

        local vis = {}
        for i = 1, nItems do
            local it = items[i]
            local c = it.cell
            local dx = c.px - rx
            local dz = c.pz - rz
            local dSq = dx * dx + dz * dz
            if dSq <= MAX_DIST_SQ then
                vis[#vis + 1] = { item = it, score = it.prio + dSq }
            end
        end

        if #vis > MAX_DRAW then
            table.sort(vis, function(a, b2) return a.score < b2.score end)
        end

        local drawIdx = 0
        local limit = math.min(#vis, MAX_DRAW)
        for i = 1, limit do
            local it = vis[i].item
            local sp, onScr = WorldToScreen(it.cell.topCenter)
            if onScr then
                drawIdx = drawIdx + 1
                local d = dots[drawIdx]
                d.Position = sp
                d.Color = it.col
                d.Visible = true
            end
        end

        for i = drawIdx + 1, MAX_DRAW do
            dots[i].Visible = false
        end
    end)
end)

notify("Minesweeper CSP loaded! Press [H] to toggle.", "Minesweeper", 3)
print("[Matcha Minesweeper] CSP Dot overlay ready (Press H to toggle).")
