# CompositeBand 阻塞：SmallWindow 的 `km*/mm*` 表缺 A 线素数

> 2026-12-11 17:40，`deepseek-opencode`

## 现象

云端 `lake build ...CompositeBand` 在
`CompositeBand.lean:651` 的 `routes2_bool` 上失败（`decide +kernel` 直接证否）：

```
((List.range 11).all fun j => route2Bool 11 32 (km32 11) (mm32 11) j && ... ) = true is false
((List.range 13).all fun j => ... ) = true is false
...
```

`AlgebraTrace` 之外，这是 q=11 链路的下一个卡点。

## 根因

`CompositeBand.lean` 里 SmallWindow 的掩码表：
```
def km32/mm32 : ℕ → ℕ | _ => 0
def km16/mm16 : ℕ → ℕ | 19,20,23,24,28,29 => ...
def km8/mm8   : ℕ → ℕ | 12,16,19,20,23,24,28,29 => ...
def km4/mm4   : ℕ → ℕ | 12,16,19,20,23,24,28,29 => ...
def km2/mm2   : ℕ → ℕ | 12,16,19,20,23,24,28,29 => ...
def km1/mm1   : ℕ → ℕ | 12,16,19,20,23,24,28,29 => ...
```
这些表是**偶数/合数任务**（12,16,19,20,23,24,28,29）的生成结果，
没有 A 线素数 `11, 13, 17, 31, 37, 41` 的条目；`_ => 0` 会让
`route2Bool q k 0 0 j` 退化成 “必须 b=a”，而 `position (2k) j ≠ position k j`，所以 `decide` 证否。

## 建议修法（请 Gemini 生成掩码）

1. 用生成这些表的脚本（`gen_blocks_base_fac.py` 或 4965/1e6f865 对应生成器）补
   `q ∈ {11,13,17,31,37,41}` 的 `km32/mm32, km16/mm16, km8/mm8, km4/mm4, km2/mm2, km1/mm1`；
   掩码语义与现有条目一致：每个 `k` 阶段把 `position (2*k) j` 的 bit 搬到 `position k j`，
   保证 `km ⋯ mm` 的位不重叠、且 `km.testBit a/mm.testBit a` 与 `Route30` 的目标一致。
2. 生成后先在本地用 Python/Lean 小探针验证：
   - `route2Bool q 32 ... j` 对 `j < q` 全 true；
   - `Route30` 的 `a<p/b<p/km<2^p/mm<2^p` 成立。
3. 更新 `sw_basis2`/`sw_matrix2` 依赖的 `routes2_bool` 即可；其余证明不用改。
4. 顺带检查 `sw_cap_le` 的 `q ≤ 51` 和 `km1` 表的 bit 长度：A 线素数 q=41 时 `8*q=328` bit，
   现有 `mm1 41` 的 `0x...` 是否覆盖到第 328 位。

## 影响

- `SharedScalars` 另有独立阻塞（见 `SHAREDSCALARS_BLOCKER.md`，105 GB `conv whnf`）。
- `CompositeBand` 修好后，`Q11Blocks` 可以直接继续；`Q11BaseFac` 还需 `AlgebraAll`。
