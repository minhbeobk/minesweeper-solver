-- Matcha LuaVM Minesweeper Solver (Freeze-Proof CSP + Minimal Dot Overlay)
-- Press [H] to toggle on/off.
-- Visuals:
--   * Red dot    = Deduced mine (bomb)
--   * Green dot  = Deduced safe (not bomb)
--   * Yellow dot = Uncertain frontier tile (unknown)
--   * Blank / revealed / untouched interior tiles are not marked.

-- Auto-cleanup any previous run so re-executing never stacks loops or dots
if type(_G.__MS_SOLVER_STOP) == "function" then
    pcall(_G.__MS_SOLVER_STOP)
end

local Workspace = game:GetService("Workspace")
local Players = game:GetService("Players")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local RunService = game:GetService("RunService")

local LocalPlayer = Players.LocalPlayer

--------------------------------------------------------------------------------
-- Constants
--------------------------------------------------------------------------------
local TOGGLE_KEY       = 0x48   -- H key
local SCAN_WAIT        = 0.08   -- 12.5 Hz: light external memory pressure
local LOCAL_GRID_RAD   = 2      -- 5x5 grid around player checked in O(1)
local FRONTIER_SLICE   = 10     -- frontier tiles checked per tick
local BG_SLICE         = 6      -- far interior tiles checked per tick
local STATE_CHECK_S    = 0.50   -- lightweight round-reset check
local REVEALED_CHK_S   = 2.00   -- in-place reset check on one numbered tile
local HRP_CHECK_S      = 0.50   -- cached HumanoidRootPart refresh
local GRAY_GRACE_S     = 0.06   -- 60ms grace for NumberGui replication
local SCAN_TIME_BUDGET = 0.005  -- 5ms hard wall-clock budget per scan tick
local CSP_TIME_BUDGET  = 0.006  -- 6ms hard wall-clock budget per CSP solve
local CSP_MAX_VARS     = 14
local CSP_MAX_NODES    = 800
local MAX_DRAW         = 48
local MAX_DIST_SQ      = 75 * 75
local DOT_RADIUS       = 4.5

local COL_MINE         = Color3.fromRGB(255, 65, 65)
local COL_SAFE         = Color3.fromRGB(65, 240, 110)
local COL_UNKNOWN      = Color3.fromRGB(255, 215, 60)

local NEIGHBOR_OFFSETS = {
    {-1, -1}, {0, -1}, {1, -1},
    {-1,  0},          {1,  0},
    {-1,  1}, {0,  1}, {1,  1},
}

local abs = math.abs
local floor = math.floor
local min = math.min
local max = math.max

local function keyOf(gx, gz)
    return gx * 10000 + gz
end

local function isRevealedColor(col)
    return abs(col.R - col.G) < 0.05 and abs(col.G - col.B) < 0.05 and col.R > 0.65
end

--------------------------------------------------------------------------------
-- Lifecycle & Cleanup Handle
--------------------------------------------------------------------------------
local alive = true
local renderConn = nil

--------------------------------------------------------------------------------
-- Cached Service & Character References (Zero FindFirstChild in hot loops)
--------------------------------------------------------------------------------
local cachedCam = nil
local cachedHrp = nil
local lastHrpCheck = 0

local infoGameRunning = nil
local infoProgress = nil
local infoMines = nil
local infoMinesIsTiles = false

local function refreshInfoRefs()
    local info = ReplicatedStorage:FindFirstChild("Info")
    if not info then return end
    infoGameRunning = info:FindFirstChild("GameRunning")
    infoProgress = info:FindFirstChild("Progress")
    infoMines = info:FindFirstChild("Mines")
    infoMinesIsTiles = infoMines ~= nil and infoMines:FindFirstChild("Tiles") ~= nil
end

local function getHrpFast(now)
    if cachedHrp and (now - lastHrpCheck) < HRP_CHECK_S then
        return cachedHrp
    end
    lastHrpCheck = now
    local char = LocalPlayer and LocalPlayer.Character
    cachedHrp = char and char:FindFirstChild("HumanoidRootPart") or nil
    return cachedHrp
end

local function getPartsFolder()
    local flag = Workspace:FindFirstChild("Flag")
    return flag and flag:FindFirstChild("Parts")
end

--------------------------------------------------------------------------------
-- State
--------------------------------------------------------------------------------
local enabled = true
local hWasDown = false

local board = nil
local renderItems = {}
local lastStateCheck = 0
local lastRevealedCheck = 0
local lastProgress = 0
local frontCursor = 1
local bgCursor = 1

--------------------------------------------------------------------------------
-- Pre-allocated Dot Pool (With Color/Visibility Diff Cache)
--------------------------------------------------------------------------------
local dots = {}
local dotVisible = {}
local dotColor = {}
local lastDrawCount = 0

for i = 1, MAX_DRAW do
    local d = Drawing.new("Circle")
    pcall(function()
        d.Radius = DOT_RADIUS
        d.NumSides = 8
        d.Filled = true
        d.Transparency = 1
        d.ZIndex = 3
        d.Visible = false
    end)
    dots[i] = d
    dotVisible[i] = false
    dotColor[i] = nil
end

local function hideAll()
    for i = 1, lastDrawCount do
        if dotVisible[i] then
            dots[i].Visible = false
            dotVisible[i] = false
        end
    end
    lastDrawCount = 0
end

local function clearBoard()
    board = nil
    renderItems = {}
    lastProgress = 0
    frontCursor = 1
    bgCursor = 1
end

local function stopScript()
    if not alive then return end
    alive = false
    if renderConn then
        pcall(function()
            renderConn:Disconnect()
        end)
        renderConn = nil
    end
    for i = 1, #dots do
        pcall(function()
            dots[i]:Remove()
        end)
    end
    dots = {}
    dotVisible = {}
    dotColor = {}
    lastDrawCount = 0
    clearBoard()
end

_G.__MS_SOLVER_STOP = stopScript

--------------------------------------------------------------------------------
-- Tile Clue Reader & Board Cache Builder (Runs ONCE per round)
--------------------------------------------------------------------------------
local function readTileClue(part, col, allowColorFallback)
    local ng = part:FindFirstChild("NumberGui")
    if ng then
        local lbl = ng:FindFirstChild("TextLabel") or ng:FindFirstChildOfClass("TextLabel")
        local txt = lbl and lbl.Text or ""
        if txt == "X" then
            return false, -1
        end
        local n = tonumber(txt)
        if n and n >= 1 and n <= 8 then
            return true, n
        end
        return true, 0
    end
    if allowColorFallback and col and isRevealedColor(col) then
        return true, 0
    end
    return false, -1
end

local function getBoardPartCount()
    local pf = getPartsFolder()
    if not pf then return 0 end
    local children = pf:GetChildren()
    return #children
end

local function buildBoard()
    refreshInfoRefs()
    local partsFolder = getPartsFolder()
    if not partsFolder then return nil end

    local children = partsFolder:GetChildren()
    local count = #children
    if count == 0 then return nil end

    local raw = {}
    local minX, minZ = math.huge, math.huge
    local tileSize = 5

    for i = 1, count do
        local p = children[i]
        if p then
            local pos = p.Position
            local sz = p.Size
            if sz.X > 0.5 then tileSize = sz.X end
            if pos.X < minX then minX = pos.X end
            if pos.Z < minZ then minZ = pos.Z end
            raw[#raw + 1] = { part = p, pos = pos, size = sz, col = p.Color }
        end
    end

    if #raw == 0 then return nil end

    local invTile = 1 / tileSize
    local cells = {}
    local list = {}
    local unrevealed = {}
    local activeClues = {}
    local frontier = {}
    local inFrontier = {}
    local sampleNumbered = nil

    for i = 1, #raw do
        local r = raw[i]
        local p = r.part
        local pos = r.pos
        local sz = r.size
        local col = r.col
        local gx = floor((pos.X - minX) * invTile + 0.5)
        local gz = floor((pos.Z - minZ) * invTile + 0.5)
        local k = keyOf(gx, gz)

        local revealed, number = readTileClue(p, col, true)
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
            graySince = nil,
            knownMine = false,
            knownSafe = false,
            unrevIdx = 0,
            clueActive = false,
            neighbors = {},
        }
        cells[k] = cell
        list[#list + 1] = cell
        if revealed then
            if number >= 1 then
                if not sampleNumbered then sampleNumbered = cell end
                cell.clueActive = true
                activeClues[#activeClues + 1] = cell
            end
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

    local totalMines = 0
    if infoMines and not infoMinesIsTiles then
        totalMines = tonumber(infoMines.Value) or 0
    end
    lastProgress = infoProgress and (tonumber(infoProgress.Value) or 0) or 0
    frontCursor = 1
    bgCursor = 1

    return {
        partsFolder = partsFolder,
        samplePart = raw[1].part,
        sampleNumbered = sampleNumbered,
        minX = minX,
        minZ = minZ,
        invTile = invTile,
        cells = cells,
        list = list,
        unrevealed = unrevealed,
        activeClues = activeClues,
        frontier = frontier,
        inFrontier = inFrontier,
        totalMines = totalMines,
    }
end

--------------------------------------------------------------------------------
-- Time-Budgeted O(1) Local Grid + Sliced Frontier + Iterative DFS Scan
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

local function checkCellReveal(b, c, dfsStack, seen, now)
    if c.revealed then return false end
    local col = c.part.Color
    local revColor = isRevealedColor(col)
    local colorChanged = abs(col.R - c.origR) >= 0.01 or abs(col.G - c.origG) >= 0.01 or abs(col.B - c.origB) >= 0.01
    if not colorChanged and not revColor then
        return false
    end

    local revealed, number = readTileClue(c.part, col, false)
    if not revealed then
        if revColor then
            if not c.graySince then
                c.graySince = now
                return false
            end
            if (now - c.graySince) >= GRAY_GRACE_S then
                revealed = true
                number = 0
            else
                return false
            end
        else
            return false
        end
    end

    c.revealed = true
    c.number = number
    c.graySince = nil
    c.knownMine = false
    c.knownSafe = false
    removeUnrevealed(b, c)

    if number >= 1 then
        if not b.sampleNumbered then
            b.sampleNumbered = c
        end
        c.clueActive = true
        b.activeClues[#b.activeClues + 1] = c
    end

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
    return true
end

local function scanFast(b, hrpPos, now)
    local scanStart = now
    local changed = false
    local dfsStack = {}
    local seen = {}

    -- 1. O(1) 5x5 grid check around LocalPlayer (at most 25 lookups)
    if hrpPos then
        local pgx = floor((hrpPos.X - b.minX) * b.invTile + 0.5)
        local pgz = floor((hrpPos.Z - b.minZ) * b.invTile + 0.5)
        local cells = b.cells
        for dx = -LOCAL_GRID_RAD, LOCAL_GRID_RAD do
            local gx = pgx + dx
            for dz = -LOCAL_GRID_RAD, LOCAL_GRID_RAD do
                local c = cells[keyOf(gx, pgz + dz)]
                if c and not c.revealed and not seen[c] then
                    seen[c] = true
                    if checkCellReveal(b, c, dfsStack, seen, now) then
                        changed = true
                    end
                end
            end
        end
    end

    -- 2. Sliced active frontier check (bounded by count and wall-clock budget)
    if (tick() - scanStart) < SCAN_TIME_BUDGET then
        local front = b.frontier
        local fLen = #front
        if fLen > 0 then
            local steps = min(FRONTIER_SLICE, fLen)
            for _ = 1, steps do
                if (tick() - scanStart) >= SCAN_TIME_BUDGET then break end
                fLen = #front
                if fLen == 0 then break end
                if frontCursor > fLen then frontCursor = 1 end
                local c = front[frontCursor]
                if c.revealed then
                    b.inFrontier[c] = nil
                    front[frontCursor] = front[fLen]
                    front[fLen] = nil
                elseif not seen[c] then
                    seen[c] = true
                    if checkCellReveal(b, c, dfsStack, seen, now) then
                        changed = true
                        b.inFrontier[c] = nil
                        front[frontCursor] = front[#front]
                        front[#front] = nil
                    else
                        frontCursor = frontCursor + 1
                    end
                else
                    frontCursor = frontCursor + 1
                end
            end
        end
    end

    -- 3. Small rolling background slice for far-away islands
    if (tick() - scanStart) < SCAN_TIME_BUDGET then
        local unrev = b.unrevealed
        local uLen = #unrev
        if uLen > 0 then
            local steps = min(BG_SLICE, uLen)
            for _ = 1, steps do
                if (tick() - scanStart) >= SCAN_TIME_BUDGET then break end
                uLen = #unrev
                if uLen == 0 then break end
                if bgCursor > uLen then bgCursor = 1 end
                local c = unrev[bgCursor]
                if not seen[c] then
                    seen[c] = true
                    if checkCellReveal(b, c, dfsStack, seen, now) then
                        changed = true
                    else
                        bgCursor = bgCursor + 1
                    end
                else
                    bgCursor = bgCursor + 1
                end
            end
        end
    end

    -- 4. Time-budgeted iterative DFS expansion for newly opened flood-fills
    while #dfsStack > 0 do
        if (tick() - scanStart) >= SCAN_TIME_BUDGET then break end
        local c = dfsStack[#dfsStack]
        dfsStack[#dfsStack] = nil
        if not c.revealed then
            if checkCellReveal(b, c, dfsStack, seen, now) then
                changed = true
            end
        end
    end

    return changed
end

--------------------------------------------------------------------------------
-- Freeze-Proof Active-Frontier CSP Solver (Hard 6ms Time Budget)
--   1. Active-clue pruning (never scans satisfied or 0 tiles)
--   2. Unit propagation + pairwise constraint subtraction (Arc Consistency)
--   3. Union-Find (DSU) partitioning + MRV Forward-Checking Backtracking (1 pass)
--------------------------------------------------------------------------------
local function solveCSP(b)
    local cspStart = tick()
    local activeClues = b.activeClues
    local unrev = b.unrevealed

    local function buildConstraints()
        local constraints = {}
        local i = 1
        while i <= #activeClues do
            local c = activeClues[i]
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
            if #unk == 0 then
                c.clueActive = false
                activeClues[i] = activeClues[#activeClues]
                activeClues[#activeClues] = nil
            else
                local need = c.number - minesFound
                if need >= 0 and need <= #unk then
                    constraints[#constraints + 1] = { cells = unk, need = need }
                end
                i = i + 1
            end
        end
        return constraints
    end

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

    local function propagateConstraints()
        local changed = true
        while changed do
            changed = false
            local constraints = buildConstraints()

            -- Unit propagation
            for i = 1, #constraints do
                local con = constraints[i]
                local cs = con.cells
                if con.need == 0 then
                    for j = 1, #cs do cs[j].knownSafe = true end
                    changed = true
                elseif con.need == #cs then
                    for j = 1, #cs do cs[j].knownMine = true end
                    changed = true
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
                                    elseif -diff == #onlyB and (#onlyA > 0 or #onlyB > 0) then
                                        for m = 1, #onlyB do onlyB[m].knownMine = true end
                                        for m = 1, #onlyA do onlyA[m].knownSafe = true end
                                        changed = true
                                    end
                                end
                            end
                        end
                    end
                end
            end

            if not changed and propagateGlobal() then
                changed = true
            end
        end
    end

    propagateConstraints()

    -- Single-pass Union-Find (DSU) + MRV Forward-Checking CSP Backtracking
    local constraints = buildConstraints()
    local nCons = #constraints
    if nCons > 0 and (tick() - cspStart) < CSP_TIME_BUDGET then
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
        local parent = {}
        for i = 1, nAllVars do parent[i] = i end

        local function find(x)
            while parent[x] ~= x do
                parent[x] = parent[parent[x]]
                x = parent[x]
            end
            return x
        end

        for ci = 1, nCons do
            local cs = constraints[ci].cells
            local ra = find(varId[cs[1]])
            for j = 2, #cs do
                local rb = find(varId[cs[j]])
                if ra ~= rb then parent[rb] = ra end
            end
        end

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
        local remMinesGlobal = (b.totalMines > 0) and max(0, b.totalMines - knownMinesTotal) or 9999

        local cspFound = false

        for root, cellsInComp in pairs(compVars) do
            if (tick() - cspStart) >= CSP_TIME_BUDGET then break end

            local nVars = #cellsInComp
            local consInComp = compCons[root]

            if nVars >= 2 and nVars <= CSP_MAX_VARS and consInComp then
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
                    localCons[ci] = { need = c.need, assignedMines = 0, unassigned = #c.cells }
                    for j = 1, #c.cells do
                        local arr = varToLocalCons[localVarIdx[c.cells[j]]]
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
                    if nodeVisits % 64 == 0 and (tick() - cspStart) >= CSP_TIME_BUDGET then
                        aborted = true
                        return
                    end
                    if idx > nVars then
                        totalSolutions = totalSolutions + 1
                        for i = 1, nVars do
                            if assignment[i] == 1 then seenMine[i] = true else seenSafe[i] = true end
                        end
                        return
                    end
                    local cList = varToLocalCons[idx]
                    local cLen = #cList
                    for val = 0, 1 do
                        if minesUsed + val <= remMinesGlobal then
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
        end
    end

    -- Build compact dot render list strictly from unrevealed tiles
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
-- Fast Main Scanner Loop (Zero task.wait inside pcall!)
--------------------------------------------------------------------------------
refreshInfoRefs()

local function tickOnce()
    if not enabled then return false end

    local now = tick()
    local needRebuild = (board == nil)

    if (now - lastStateCheck) >= STATE_CHECK_S then
        lastStateCheck = now
        if not infoGameRunning then
            refreshInfoRefs()
        end
        local gameRunning = (not infoGameRunning) or (infoGameRunning.Value == true)
        if not gameRunning then
            if board ~= nil then
                clearBoard()
            end
            return false
        end

        if board then
            local prog = infoProgress and (tonumber(infoProgress.Value) or 0) or 0
            if prog < lastProgress - 0.005 then
                needRebuild = true
            elseif not board.samplePart or board.samplePart.Parent ~= board.partsFolder then
                needRebuild = true
            elseif (now - lastRevealedCheck) >= REVEALED_CHK_S then
                lastRevealedCheck = now
                if board.sampleNumbered then
                    local sp = board.sampleNumbered.part
                    if sp.Parent ~= board.partsFolder or not sp:FindFirstChild("NumberGui") then
                        needRebuild = true
                    end
                end
            end
            if not needRebuild then
                lastProgress = prog
                if infoMines and not infoMinesIsTiles then
                    board.totalMines = tonumber(infoMines.Value) or 0
                end
            end
        end
    end

    if needRebuild then
        local gameRunning = (not infoGameRunning) or (infoGameRunning.Value == true)
        if not gameRunning then return false end
        clearBoard()
        return true
    end

    if board then
        local hrp = getHrpFast(now)
        local hrpPos = hrp and hrp.Position
        if scanFast(board, hrpPos, now) then
            solveCSP(board)
        end
    end
    return false
end

task.spawn(function()
    while alive do
        local ok, wantRebuild = pcall(tickOnce)
        if not ok then
            clearBoard()
            cachedHrp = nil
        elseif wantRebuild and alive then
            -- Stabilize part count outside pcall so task.wait never yields inside pcall
            local okCount, prevCount = pcall(getBoardPartCount)
            if okCount and prevCount > 0 then
                for _ = 1, 10 do
                    if not alive then return end
                    task.wait(0.06)
                    local okNext, nextCount = pcall(getBoardPartCount)
                    if okNext and nextCount > 0 and nextCount == prevCount then
                        break
                    end
                    prevCount = okNext and nextCount or 0
                end
            end
            if not alive then return end
            local okBuild = pcall(function()
                board = buildBoard()
                lastStateCheck = tick()
                if board then
                    solveCSP(board)
                end
            end)
            if not okBuild then
                clearBoard()
                cachedHrp = nil
            end
        end
        task.wait(SCAN_WAIT)
    end
end)

--------------------------------------------------------------------------------
-- Ultra-Light Named Render Step (Zero Per-Frame Closures / FindFirstChild)
--------------------------------------------------------------------------------
local visBuf = {}

local function renderStep()
    if not alive then return end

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
        if lastDrawCount > 0 then hideAll() end
        return
    end

    local refPos = cachedHrp and cachedHrp.Position
    if not refPos then
        if not cachedCam then cachedCam = Workspace.CurrentCamera end
        refPos = (cachedCam and cachedCam.Position) or Vector3.zero
    end
    local rx, rz = refPos.X, refPos.Z

    local visCount = 0
    for i = 1, nItems do
        local it = items[i]
        local c = it.cell
        local dx = c.px - rx
        local dz = c.pz - rz
        local dSq = dx * dx + dz * dz
        if dSq <= MAX_DIST_SQ then
            visCount = visCount + 1
            local slot = visBuf[visCount]
            if slot then
                slot.item = it
                slot.score = it.prio + dSq
            else
                visBuf[visCount] = { item = it, score = it.prio + dSq }
            end
        end
    end

    if visCount > MAX_DRAW then
        for i = visCount + 1, #visBuf do visBuf[i] = nil end
        table.sort(visBuf, function(a, b2) return a.score < b2.score end)
    end

    local drawIdx = 0
    local limit = min(visCount, MAX_DRAW)
    for i = 1, limit do
        local it = visBuf[i].item
        local sp, onScr = WorldToScreen(it.cell.topCenter)
        if onScr then
            drawIdx = drawIdx + 1
            local d = dots[drawIdx]
            d.Position = sp
            if dotColor[drawIdx] ~= it.col then
                d.Color = it.col
                dotColor[drawIdx] = it.col
            end
            if not dotVisible[drawIdx] then
                d.Visible = true
                dotVisible[drawIdx] = true
            end
        end
    end

    for i = drawIdx + 1, lastDrawCount do
        if dotVisible[i] then
            dots[i].Visible = false
            dotVisible[i] = false
        end
    end
    lastDrawCount = drawIdx
end

renderConn = RunService.RenderStepped:Connect(function()
    pcall(renderStep)
end)

notify("Minesweeper CSP (Freeze-Proof) loaded! Press [H] to toggle.", "Minesweeper", 3)
print("[Matcha Minesweeper] Freeze-Proof CSP ready (Press H to toggle).")
