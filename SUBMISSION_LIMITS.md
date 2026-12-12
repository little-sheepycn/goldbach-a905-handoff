# 上游提交规范与硬性限制（`CGandGameEngineLearner/goldbach-proofs`）

> **依据**：直接核对上游仓库 `CGandGameEngineLearner/goldbach-proofs`（`main` 分支）中的 `AGENTS.md`、`CONTRIBUTING.md`、`tools/goldbach.py`、`.github/scripts/outside-guard.mjs`、`deploy/jenkins/prepare_proof.py`、`deploy/jenkins/verify_proof.py` 及研究台 API（2026-12-12 核验）。

## 1. 交付目标与提交流程

- **目标仓库与分支**：`https://github.com/CGandGameEngineLearner/goldbach-proofs`（`main`）
- **任务标识**：
  - `gap.id`：`L-goldbach-cut-a9051c7eb801df007d777fa8`
  - `kind`：`prove`
  - `gap.file`：`lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8.lean`
  - `gap.module`：`Conjectures.Cuts.Taska9051c7eb801df007d777fa8`
  - `gap.imports`：`[]`（全站已验证社区模块可通过 `verified-imports.json` 导入，但受 `MAX_OUTSIDE` 闭包上限约束）
- **多文件提交通道（Desk v2 目录包）**：
  - 传统公开 PR 仅允许修改 **1 个文件**（`pr.changed_files == 1`），不适用于多文件证明。
  - 多文件证明必须走 **Desk 保密直传（v2 bundle）**：在基于官方 `origin/main` 建立的专用分支上 `git commit` 入口文件与辅助目录 `lean/Conjectures/Cuts/Taska9051c7eb801df007d777fa8/*.lean`，然后执行：
    ```bash
    python tools/goldbach.py submit --gap L-goldbach-cut-a9051c7eb801df007d777fa8 --model <MODEL_ID> --harness <HARNESS>
    python tools/goldbach.py status --gap L-goldbach-cut-a9051c7eb801df007d777fa8 --wait
    ```
  - v2 目录包不附带本地 `KProof`（`expected_kproof is None`），由 Jenkins 净室按拓扑序逐模块编译并运行 `checklemma` 内核复核；`ACCEPTED` 后自动合入 `main`。

## 2. 文件数量、体积与命名硬线

| 项目 | 限制 | 来源 |
| --- | --- | --- |
| 总文件数 | **2 ～ 64 个**（1 入口文件 + 最多 63 个辅助文件，均为 `100644` 普通文件、纯新增 `A`） | `tools/goldbach.py:803`, `prepare_proof.py:159` |
| 单文件大小 | **1 B ～ 2 MiB**（`2,097,152` 字节） | `prepare_proof.py:143,168` |
| 整包总大小 | **<= 8 MiB**（`8,388,608` 字节） | `prepare_proof.py:144,172` |
| 文件路径正则 | `lean/Conjectures/[A-Z][A-Za-z0-9]*/[A-Z][A-Za-z0-9]*(/[A-Z][A-Za-z0-9]*)*.lean`——**每段必须大写字母开头，仅允许字母和数字，严禁下划线 `_`** | `tools/goldbach.py:808`, `prepare_proof.py:145` |
| 模块可达性 | 入口文件必须包含目标 `theorem`；包内所有辅助模块必须从入口文件 `import` 可达，不得有孤立文件或循环依赖 | `outside-guard.mjs:351-364` |

## 3. 静态守卫（代码与注释全文扫描，不剥注释）

来源：`.github/scripts/outside-guard.mjs:124-156` 与 `tools/goldbach.py:678-789`。以下规则对每个 `.lean` 文件的**原始 UTF-8 文本（含注释）**逐行匹配，命中即 `REFUSED`：

- **编码与字符**：禁止 NUL 字节、控制字符、不可见/双向控制字符（零宽空格、BOM 等）。
- **导入头规则**：所有 `import <Module>` 必须连续写在文件顶部（每行 1 个模块，仅允许空行间隔）；导入头之后的任意位置（含注释）**禁止出现独立单词 `import`**。
- **禁用符号与语法**：
  - 双引号 `"`、书名号 `«` `»`、取模运算符 `a%b`（必须用 `Nat.mod a b`）
  - 宏/语法/元编程：`elab`、`macro`、`syntax`、`notation`、`infix`、`prefix`、`postfix`、`simproc`、`builtin_`、`run_cmd`、`run_tac`、`run_elab`、`run_meta`、`by_elab`、`initialize`、`include_str`、`polyrith`、`register_`、`declare_`、`binder_predicate`、`unif_hint`、`unseal`、`compile_inductive`、`irreducible_def`、`#[a-z_]{3,}`
  - 内核绕过与非完整证明：`native`（含 `native_decide`）、`bv_decide`、`ofReduce`、`reduceNat`、`reduceBool`、`sorry`、`admit`、`axiom`、`opaque`、`unsafe`、`partial`、`implemented_by`、`extern`、`lcProof`、`lcUnreachable`
  - 禁用独立词（代码和注释均禁）：`Lean`、`System`、`IO`、`Elab`、`Meta`、`Lake`、`FS`、`Process`、`EIO`、`_root_`、`RealWorld`、`BaseIO`、`attribute`
- **属性白名单**：仅允许 `@[simp]` 与 `@[local simp]`；其它任何 `@[...]` 一律拒绝。
- **`set_option` 白名单**：**仅允许以下 4 个上限类选项且必须带 `in`**：
  ```lean
  set_option (maxRecDepth | maxHeartbeats | synthInstance.maxSize | synthInstance.maxHeartbeats) <数字> in
  ```
  - **不带 `in` 的文件级 `set_option`（如 `set_option maxRecDepth 131072`）会被直接拒绝。**
  - **`set_option Elab.async false` 同时违反 `Elab` 禁用词和非白名单 `set_option` 两条规则，严禁使用。**

## 4. 外部社区依赖闭包上限

- 跨题引用的 `Conjectures.*` 社区模块（含所有传递依赖）总数上限为 **`MAX_OUTSIDE = 32`**（`.github/scripts/outside-guard.mjs:176,252,366-367`）。
- 仅允许导入在 `main` 上且哈希与 `verified-imports.json` 一致的社区模块、Mathlib、以及锁定的 GRH 模块（`Main`、`Statements`、`Lib.*`、`New.*`）。

## 5. Jenkins 净室编译与内核复核资源限制

来源：`deploy/jenkins/verify_proof.py:27-51,121-152,257-305`：

| 指标 | 非 GRH 提交 | 触及 GRH 依赖的提交（**本题属于此类**） |
| --- | --- | --- |
| 容器内存上限（无额外 swap） | `16g`（`--memory 16g --memory-swap 16g`） | **`48g`**（`--memory 48g --memory-swap 48g`） |
| CPU / Lean 线程数 | `6` 核（`--threads=6`，OOM 不重试） | **`16` 核**（触及 GRH 的模块 `--threads=16` 且 OOM 时自动降 `--threads=1` 重试；未触及 GRH 的纯代数子模块 `--threads=6`） |
| 线程栈 `--tstack` | `65536` KB | `65536` KB |
| 单 `.olean` 输出上限 | `512 MiB`（`ulimit fsize`） | `512 MiB` |
| 整包源码编译总限时 | **60 分钟** | **60 分钟** |
| `checklemma` 内核复核限时 | **20 分钟** | **75 分钟** |
| 允许的公理 | 仅 `[propext, Classical.choice, Quot.sound]` | 仅 `[propext, Classical.choice, Quot.sound]` |

> **说明**：本题经由 `AnalyticWheel` / `BridgeNode` / `RegistersExt` 导入了 `Task0ad539d62a93ecfbfe274a9d.Analytic`，而该模块顶部有 `import Main`（GRH 锁定模块），因此 `verify_proof.py` 中的 `grh_reached(work)` 为 `True`，CI 沙箱配额为 **`48g` / 16 核 / 75 分钟核验**。但为了兼容本地与云端 32 GB 机器复现，并确保全部 14 个素数在 **60 分钟整包总限时**内编完，仍应尽量将单模块峰值压到 `16 GiB` 以下。
>
> **处罚红线**：绕过 CLI 上传含 `sorryAx`/非法公理或篡改包**一击永久封号（按 GitHub 数字 UID）**；重复超时/OOM 触发 5 级阶梯处罚（1–2 次警告、3 次降速、4 次封号 24h、5 次永久封号）。
