# SharedScalars 阻塞：`conv whnf` 在 refMod 9 上爆到 105 GB

> 角色：`deepseek-opencode`，2026-12-11 17:30
> 文件：`lean/.../SharedScalars.lean`（q11-drafts 补丁）

## 1. 现象（云端实测）

`lake build ...SharedScalars` 在 `box17_1`（`SharedScalars.lean:119`）
```
private noncomputable def box17_1 : {v : ℕ // v = scalarInput30 (q := 17) Q9Base.base} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
```
跑到 **105 GB RSS / 105 s 仍未结束**，被手动终止。`Q11Blocks`、`Q11BaseFac` 因此无法继续。

## 2. 根因

`scalarInput30`（`SharedScalars.lean:23`）是
```
trim 64 (span q 1) (∑ c ∈ range (Cyclic.size r0), base.data 64 c)
```
`base.data 64 c` 每次都要对一条巨大的 packed Nat 做 `>>> (64*c)`；
对 `Q9Base`（`size 9 = 294113`）就是 294k 次、每次 O(几 MB) 的移位，
合计 O(N²) ≈ 8e10 个 word 操作。4965 的旧 `SharedScalars4` 也用过这个写法，
但它对应的 refMod 9 参考量级/缓存与我们的 292480 不同；我们的 refMod 9 直接撞墙。

`Q27Base`（refMod 25，~145k）约 1/4 的量级，也很可能 >16 GB；
`Q49Base`（refMod 49，~72k）相对可行，但同样不值得重复算。

## 3. 建议修法（请 Gemini 直接改 `SharedScalars.lean`）

**不要再用 `scalarInput30` / `initial30` 从 `base.data` 求和。**
Task0ad 已经有现成的、已用 `seed.scalar` + `decide +kernel` 验证过的 family scalar：

| refMod | 现成对象 | span |
|---|---|---|
| 9 | `PrimePowerAP.Q9Family.s1 : ScalarLayers.Scalar 9 1` | 294113 |
| 25 | `PrimePowerAP.Q25Family.s1 : ScalarLayers.Scalar 25 1` | 144650 |
| 49 | `PrimePowerAP.Q49Family.s1 : ScalarLayers.Scalar 49 1` | 72145 |

它们的数据是 `seed.scalar` 的 `trim 64 (span r0 1)`，**不是**逐 chunk 求和。
我们的 `SP30 q 1` 就是 `PackedPower.SP (refMod q) 1`，与这些 scalar 的多项式严格相同。

### 3a. refMod 9（q=11,13,17）
`span 17 1 = 292480 < ScalarLayers.span 9 1 = 294113`，可以直接照抄
`GroupAll.trimScalar30` 的证明，把 `ScalarLayers.Scalar 9 1` 裁到 `Scalar30 q 1`。

### 3b. refMod 25 / 49（q=29 / q=37）
我们的 `span 29 1 = 146560 > 144650`、`span 37 1 = 73344 > 72145`，不能直接 trim 小。
但 `ScalarLayers.Scalar` 的 `data` 就是 `SP.eval (2^64)`（不是 mod 后的余数），
而 `SP` 的次数 < 旧 span；因此它在更大的 span 上仍然 `Exact`。建议加一条小引理：
```lean
theorem exact_weaken {w n m : ℕ} {P : ℕ[X]} {x : ℕ}
    (h : ScalarLayers.Exact w m P x) (hmn : m ≤ n)
    (hsmall : P.eval (2^w) < (2^w)^m) : ScalarLayers.Exact w n P x
```
证明：`h` 给出 `x = eval % 2^(w*m)`，而 `hsmall` 使 `eval % ... = eval`，故 `x = eval`；
再用 `eval < 2^(w*m) ≤ 2^(w*n)` 得 `x = eval % 2^(w*n)`。
`hsmall` 可由 `SP` 的次数/系数界（`PackedPower` 里已有 `eval` 界）得到，或直接
`decide +kernel` 对固定的 `(refMod)` 验证 `(SP r0 1).eval (2^64) < (2^64)^m`。

然后：
```lean
Scalar30 q 1 := { data := s.data,
  correct := exact_weaken s.correct hspan hsmall,
  fits := s.fits }
```
（`s.fits` 的 `Fits` 恰好也只依赖 `SP` 系数和 `span`；span 变大时 `Fits` 是更弱的命题，可直接复用。）

### 3c. 后续 `guard`/`atOrder30`
`checks30`/`next30`/`atOrder30` 仍可原样保留；只有第一个 `s{q}_1` 的构造要换掉。

## 4. 现状
- `SharedScalars` 已终止（没有留下错误日志，只有 105 GB 的 RSS 证据）。
- `CompositeBand`/`Q11Blocks` 独立于 `SharedScalars`，可先编；`Q11BaseFac` 依赖 `AlgebraAll`。
- `AlgebraTrace` 仍在迭代（3 处已知错误：`hp1/hp2_eq` 用 4965 的 `Nat.mod_def` 证法、
  `hval` 的依赖 `dite` 改为 `simp only` + `dif_pos`、`split_ifs` 分支改用
  `by simp [ValidParity]; omega`）。
