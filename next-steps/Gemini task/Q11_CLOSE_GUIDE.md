# A 线 q=11 闭环交付说明（AnalyticWheel + BridgeAndCheck + Checks19）

## 本轮新增文件（纯增量，未改 Parameters.lean，不破坏已有 .olean）

1. `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/AnalyticWheel.lean`
   - 在 `namespace SmallModAP` 内直接定义 `errNum`、`endpointError`、`uniform`（覆盖全部 9 个 A 线素数 `{11,13,17,19,23,29,31,37,41}`，数值取自 `data/params_a905_raw.json`，已逐项验算 $4\,\mathrm{uniform}(q)+3\,\mathrm{endpointError}(q)\le 3\,\mathrm{allowance}(q)$）。
   - `SmallModAP.Rank30` + `SmallModAP.endpoint`（9 素数全覆盖）。
   - `SmallModAP.Period30` + `SmallModAP.uniform_bounds`（9 素数全覆盖，仅 4 组去重 profile：`11/13/17/19`）。

2. `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/BridgeAndCheck.lean`
   - 不依赖 `RegistersExt`：直接复用 `Task0ad539d` 内置 `PrimePowerAP.Registers.Table (refMod q)`（覆盖 $x\le 9.5\times 10^{12}$，已完全覆盖 A 线 9 个素数的阈值上限 $9.377\times 10^{12}$）和 `DistinctRegisters.rows`。
   - 补齐 `SmallModAP.node_eq_ref`、`SmallModAP.endpoints`、`SmallModAP.good_mem_slabs`、`SmallModAP.thr_eq_threshold`（解决 `Parameters.lean` 中 `node` 按 `match q` 定义带来的非定义相等问题，以及 `fac` 中 `denFactor` 化简）。
   - `CellCheck2.low_of_cells2` 直接输出 `3361` 界，并提供 `CellCheck2.of_checks_single` 供单素数立刻闭环（对接 `AnalyticHigh.high3361`）。
   - 内置 `SmallModAP.SharedPins`（`pins19` 覆盖 292480、`pins18` 覆盖 146560、`pins17` 覆盖 73344 及 9 素数统一入口 `pinsOf`），零新增文件。

3. `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/Checks19.lean`
   - `Q11Family`：汇合 `Q11Base.c1`、`Q11FacA0B{0,1}D{1,5}.layer{2..7}` 与 `SharedScalars30.scalarOf`。
   - `Q11Knots`：嵌入 `data/knots_a905.json["11"]` 全部 143 个 chunk（4565 页），调用 `PrimePowerAP.Q9Registers.table` 与 `SharedPins.pinsOf`。
   - `Q11Moments`：`lower`/`upper` 缓存 + `gate0..gate9`（10 个剩余类）。
   - `Q11Checks.q11_3361`：给出 **首个完整 3361 主定理（$q=11$）**。

## 云端编译顺序（可并行）

1. 先应用前一补丁 `goldbach-a905-handoff-unblock-sc-cb.patch`（如尚未应用），再应用本补丁 `goldbach-a905-handoff-q11-close.patch`。
2. 独立并行构建（不依赖 `AlgebraTrace`/`AlgebraAll`）：
   - `lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AnalyticWheel`
   - `lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.BridgeAndCheck`
   - `lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.SharedScalars`
   - `lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.CompositeBand`
3. 待 `AlgebraAll` + `Q11Blocks` + `Q11BaseFac` 通过后，构建首个完整素数：
   - `lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Checks19`

## 下一步推进

- 一旦 `Checks19`（`q = 11`）云端通过，即可按完全相同模板批量生成剩余 8 个 A 线素数：
  - rate $2^{19}$：`Q13Blocks/Q13BaseFac`、`Q17Blocks/Q17BaseFac` → 并入 `Checks19.lean`
  - rate $2^{18}$：`Q19/23/29Blocks`（直接复用 `Task4965`）+ `Q19/23/29BaseFac` → `Checks18.lean`
  - rate $2^{17}$：`Q31/37/41Blocks` + `Q31/37/41BaseFac` → `Checks17.lean`
