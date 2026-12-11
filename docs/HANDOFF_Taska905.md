# `L-goldbach-cut-a9051c7eb801df007d777fa8` 交接执行手册

## 1. 任务与环境现状

- **任务 ID**：`L-goldbach-cut-a9051c7eb801df007d777fa8`（约 5,459 分）
- **仓库工作树**：`/home/ycn/文档/goldbach/goldbach-work`
  - 当前分支：`goldbach/L-goldbach-cut-a9051c7eb801df007d777fa8/5feb10e4`
  - 当前租约：`lease_id: 20393`（若后台心跳已停，开工前先跑 `python3 tools/goldbach.py renew-report 20393 --problem goldbach && python3 tools/goldbach.py beat`）
- **目标文件**：
  - 入口文件：`lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8.lean`
  - 辅助目录：`lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/*.lean`
  - 冻结定理声明：
    ```lean
    theorem Conjectures.Cuts.Taska9051c7eb801df007d777fa8 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3361 : ℝ) * Real.log ↑x3))
    ```
- **腾讯云南京编译实例（32 vCPU / 123 GiB RAM）**：
  - 实例 ID：`ins-4jbbmnwm`（地域 `ap-nanjing`，IP `129.211.181.179`）
  - 登录：`ssh -i /home/ycn/下载/1.pem ubuntu@129.211.181.179`
  - 云端工作目录：`/data/goldbach-work/lean`（工具链路径 `/data/elan/toolchains/leanprover--lean4---v4.36.0/bin`）
  - **状态**：20,131 个前置依赖（Mathlib、`Main`、`Task0ad539d62a93ecfbfe274a9d`、`Task1e6f865cb896baafce502f88`、`GmUnsmoothPsiAp`）已 **100% 预编译完成**。
  - **强制省钱要求**：竞价实例，所有 `.lean` 文件必须在本地生成后再同步上云；**一旦编译核验完成（或暂停工作），立刻执行以下命令关机停费**：
    ```bash
    ~/.local/bin/tccli cvm StopInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]' --StoppedMode STOP_CHARGING
    ```

---

## 2. 已有中间产物与现成模板

所有脚本与中间数据均在 `/home/ycn/.gemini/antigravity/brain/e4c08ee2-fd75-43b4-a260-355cb0557bb3/scratch/`：

- **现成参数与数据**：
  - `params_a905_raw.json`：14 个奇素数 `3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47` 的阈值、`slabs`、`allowance`、轮子参数。
  - `group_cyclo_a905.json` & `plans_a905.json`：群分解 $C_1 \times C_{s_2} \times C_{s_3}$、22 个因子的坐标编码与新增 9 个因子 `[11, 15, 18, 20, 21, 23, 28, 36, 40]` 的整数 Lagrange 插值计划。
  - `fast_hist1.c` & `compute_knots_a905.py`：`k=1` 筛法直方图与 FFT 分段节点生成器（云端副本在 `/data/knots/`）。
- **现成代码生成器与参考模板**：
  - `scratch/gen_{registers_ext,group_all,algebra_all,bridge_and_check,analytic_wheel,blocks_base_fac}.py`
  - `scratch/Task4965_backup/*.lean`
  - 主仓已编译模板：`lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/`（素数幂 `9, 25, 27, 49`，分母正是 `3361`！）与 `lean/Conjectures/Cuts/Task1e6f865cb896baafce502f88/`（奇合数 `15, 21, 33, 35, 39, 45, 51`，分母也是 `3361`！）。

> **关键捷径**：`3 ≤ x1 ≤ 52` 的 25 个奇数 = **11 个已证奇合数/素数幂**（`9, 15, 21, 25, 27, 33, 35, 39, 45, 49, 51`，直接复用上述两个任务的定理！）+ **14 个奇素数**（`3..47`，只需为这 14 个素数生成证书）。

---

## 3. 接下来干什么、怎么干（按顺序执行）

### 第 1 步：修复并跑完 14 个素数的 `knots_a905.json`（约 3 分钟）

之前 `compute_knots_a905.py` 在 `q=3` 报 `cubicTest2 FAILED` 的根因已查明——`Mesh.lean` 的常数与 `Edges.atIndex` 递归方向不一致：
1. 在 `fast_hist1.c`、`compute_all_a905.py`、`compute_knots_a905.py` 中，将 `CAP_BIN` 和 `START_BIN` 改为与 `Task0ad539d62a93ecfbfe274a9d/Mesh.lean` 完全一致：
   - `CAP_BIN = {9: 10864959, 25: 5432479, 49: 2716239}`（原来少了 4/2/1）
   - `START_BIN = {9: 14486612, 25: 7243306, 49: 3621653}`（原来少了 5/3/2）
2. `at_index(rm, j)` 改为与 `Edges.lean:80` 完全相同的自顶向下递归（`t = at_index(rm, j // 2); sq = pair_mul(t, t); return sq if j % 2 == 0 else pair_mul(sq, u)`），同步重跑一下 `compute_all_a905.py` 更新 `topBin` / `cellCount` / `topNode`。
3. `NodeBoxes.lean:34` 的 `reciprocal z d` 用的是 Lean `Int` 向零截断除法 `int(z / d)`（而不是 Python 向下取整 `//`），在 `build_reg_table` 和 `gen_registers_ext.py` 中统一用向零截断：
   ```python
   def tdiv(a, b): return int(a // b) if a >= 0 else -int((-a) // b)
   rlo, rhi = tdiv(F_CONST * m, d), -tdiv(-F_CONST * m, d)
   ```
4. 在南京云端 `/data/knots/` 重新编译运行 `./fast_hist1 hists && python3 compute_knots_a905.py all`，生成的 `/data/knots/knots_a905.json` 用 `scp` 拉回本地 `scratch/knots_a905.json`。

---

### 第 2 步：在本地生成完整 Lean 证明包（共 63 个文件，严守静态守卫）

#### 必须遵守的 `tools/goldbach.py` 静态守卫红线
- **文件数与大小**：总文件数 `≤ 64`（1 个入口 + 最多 63 个辅助文件），单文件 `≤ 2 MiB`，总包 `≤ 8 MiB`。
- **文件名正则**：辅助文件必须匹配 `^[A-Z][A-Za-z0-9]*\.lean$` —— **严禁出现下划线 `_`**！
- **外部导入上限**：整个包直接导入的外部 `Conjectures.*` 模块总数 `≤ 32`。直接写 `import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d` 和 `import Conjectures.Cuts.Task1e6f865cb896baafce502f88`（顶层聚合模块）即可一次性拿到所有子模块，仅消耗 **2** 个配额！
- **违禁词/符号**：所有 `.lean` 文件（**含注释**）内严禁出现英文双引号 `"`、`«»`、`native`、`bv_decide`、非 `@[simp]` 属性、以及紧贴标识符的 `%`（辅助文件里取模一律写 `Nat.mod a b`，只有入口文件保留冻结声明里的 `%`）。

#### 63 个文件清单与改造要点
参照 `scratch/gen_*.py` 生成到 `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/`：

1. **`Composites.lean`（1 个）**：直接对 11 个奇合数/素数幂调用 `Task0ad539d62a93ecfbfe274a9d` 与 `Task1e6f865cb896baafce502f88`（这两个任务本身证的就是 `3361 * Real.log x` 分母，直接导出即可！）。
2. **`Parameters.lean`、`AnalyticHigh.lean`、`AnalyticWheel.lean`、`RegistersExt.lean`（4 个）**：
   - `Good q` 为 14 个奇素数 `3..47`。
   - `AnalyticHigh.lean`：用 `params_a905_raw.json` 里的 `slabs` 跑 `checkSlabD` + `tail_bound_of_grh` 覆盖 `threshold q ≤ x`。
   - **处理 `q = 43, 47`（与轮子 $W = \prod_{p \le 41} p$ 互素）**：
     - `rhoMod q = numerator / (wheel * (if q = 43 ∨ q = 47 then q else q.totient))`（即 `den_mod` 对 `3..41` 为 `W * (q-1)`，对 `43, 47` 为 `W * q`）。
     - `RegistersExt.lean`：扩充 `table9` 到 `11200`（因 `q=3` 的 `topNode ≈ 1.053e13`），复用 `table25/49` 到 `9500`，并为 `43, 47` 生成排除 `43`/`47` 倍数的 `table43`、`table47`；`SharedPins` 将 `pins19/18/17` 扩到覆盖最大 `cellCount + 1`。
     - `AnalyticWheel.lean`：当 `Nat.mod n q = a` 且 `a.Coprime q` 时自动有 `n.Coprime q`，故 `points q wheel a t = points q (q * wheel) a t`，`43, 47` 直接走轮子转移。
3. **`GroupAll.lean`、`SharedScalars3.lean`、`AlgebraAll.lean`、`BridgeAndCheck.lean`（4 个）**：
   - `GroupAll.lean` & `AlgebraAll.lean`：短和多项式加 `(product t).Coprime q` 条件（因 `q` 为素数，乘积互素等价于各分量互素，无需 `q ∣ wheel` 假设！）。
   - **`AlgebraAll.lean` 必改点**：`TraceMachine` 中原来的 4-bit 索引/权重槽位（`&&& 15`, `>>> 4`）会溢出 `d = 23`（$\varphi(23)=22 > 15$），**必须改为 8-bit 槽位**（`wgt := t &&& 255`, `idx := (t >>> 8) &&& 255`, `div := t >>> 16`）。
   - `BridgeAndCheck.lean`：在 `Long.sum_eq` 中对 `q.Prime` 拆分 `d.Coprime q`（走 `SharpLong.row`）与 `q ∣ d`（`mults` 为空集，和为 0），与 `table43/47` 对齐。
4. **`Q{19,23,29,31,37,41,43,47}Blocks.lean`（8 个）**：
   - `3, 5, 7, 11, 13, 17` 无需新建 `Blocks` 文件，直接通过 `of_divisor` 复用已编译的 `Q9CalcA`、`Q15Blocks`、`Q21Blocks`、`Q33Blocks`、`Q39Blocks`、`Q51Blocks`。
   - `19, 23, 29` 复用 `scratch/Task4965_backup/Q{19,23,29}Blocks.lean`（基于 `Q21Blocks`）。
   - `31` 基于 `Q35Blocks.lean`，**把 `b183, b184` 从 `mw` 改为 `mf`**（因 `b183` 最大间隔 33 > 31）。
   - `37, 41, 43, 47` 全部直接套用 `Q39Blocks.lean` 的 `ms/mw/mf` 划分（`mw` 到 `b185` 最大间隔 37 ≤ q）。
5. **`Base` + `Fac` + `Checks`（14 + 18 + 14 = 46 个，加上上面共 62 个辅助 + 1 个入口 = 63 个文件 ≤ 64）**：
   - 为控制单文件内存 `< 3 GiB`，防止 OOM：
     - `Q{3,5,7}Base.lean` 内直接合入各自的 `Fac`（很短）；其余 11 个素数生成 `Q{11..47}Base.lean`（共 14 个 `Base`）。
     - `Q{11,13,17,23}Fac.lean`（4 个单文件）+ `Q{19,29,31,37,41,43,47}Fac{A,B}.lean`（7 个大素数拆成 `FacA`/`FacB` 共 14 个，每个文件 ≤ 5 条因子链）。
     - `Q{3..47}Checks.lean`（14 个，填入 `knots_a905.json`）。
6. **入口文件 `Taska9051c7eb801df007d777fa8.lean`（1 个）**：
   - 对 `3 ≤ x1 ≤ 52` 且 `Odd x1` 做 `interval_cases` / 有限枚举分发到 14 个素数定理与 11 个合数定理。

生成后在本地 `/home/ycn/文档/goldbach/goldbach-work` 下跑静态检查确认零违规：
```bash
python3 -c '
import glob, pathlib, sys
sys.path.insert(0, "tools")
import goldbach as gb
files = ["lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8.lean"] + sorted(glob.glob("lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/*.lean"))
print("Total files:", len(files))
assert len(files) <= 64
for f in files:
    gb.local_check_proof(pathlib.Path(f))
print("ALL STATIC GUARD CHECKS PASSED!")
'
```

---

### 第 3 步：同步到南京云实例限制并发编译（防 OOM）

**切勿在本地跑全量 `lake build`**。把新增文件推到南京实例，用 `taskset -c 0-11` 限制 12 核并发（123 GiB / 12 核 > 10 GiB/核，绝对不爆内存）：

```bash
# 1. 本地同步源码到南京云端
tar -C /home/ycn/文档/goldbach/goldbach-work/lean -cf - \
  Conjectures/Cuts/Taska9051c7eb801df007d777fa8.lean \
  Conjectures/Cuts/Taska9051c7eb801df007d777fa8 | \
  ssh -i /home/ycn/下载/1.pem ubuntu@129.211.181.179 "tar -C /data/goldbach-work/lean -xf -"

# 2. 云端 12 核安全编译（若报错，在本地改好再同步上去重编）
ssh -i /home/ycn/下载/1.pem ubuntu@129.211.181.179 '
  export PATH=/data/elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH
  cd /data/goldbach-work/lean
  taskset -c 0-11 lake build Conjectures.Cuts.Taska9051c7eb801df007d777fa8
  lake env lean --stdin <<< "import Conjectures.Cuts.Taska9051c7eb801df007d777fa8
#print axioms Conjectures.Cuts.Taska9051c7eb801df007d777fa8"
'
```
确认 `#print axioms` 只输出 `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）。

---

### 第 4 步：立即关停南京实例并保密提交

1. **立刻关停南京竞价实例省钱（必须确认 STOPPED）**：
   ```bash
   ~/.local/bin/tccli cvm StopInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]' --StoppedMode STOP_CHARGING
   ~/.local/bin/tccli cvm DescribeInstances --region ap-nanjing --InstanceIds '["ins-4jbbmnwm"]'
   ```
2. **本地提交并走保密核验通道（严禁 `git push`！）**：
   ```bash
   cd /home/ycn/文档/goldbach/goldbach-work
   git status  # 确认只有 Taska9051c7eb801df007d777fa8.lean 及同名子目录下的 .lean 文件
   git add lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8.lean lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/
   git commit -m "Prove L-goldbach-cut-a9051c7eb801df007d777fa8"
   # 先用 python3 tools/goldbach.py models 查当前使用模型的标准 ID，再提交：
   python3 tools/goldbach.py submit --model <实际使用的标准模型ID> --harness antigravity
   python3 tools/goldbach.py status --problem goldbach
   ```
