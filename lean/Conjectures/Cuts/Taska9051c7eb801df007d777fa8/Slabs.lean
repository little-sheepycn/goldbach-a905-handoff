import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData

namespace SmallModAP.Slabs
open PrimePowerAP PrimePowerAP.FourPole

/-! # Slab tables (3361 target) for the 25 moduli of the a905 cut

Generated from `checkSlabD` (target 3361). For `q = 9,25,27,49` the threshold
coincides with the one of the verified cells of `Task0ad539d`. -/

abbrev Mods : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51]

def thr : ℕ → ℕ
  | 3 => 10530000000000
  | 5 => 9530000000000
  | 7 => 9340000000000
  | 9 => 9430000000000
  | 11 => 9290000000000
  | 13 => 9290000000000
  | 15 => 9000000000000
  | 17 => 9310000000000
  | 19 => 9320000000000
  | 21 => 9000000000000
  | 23 => 9340000000000
  | 25 => 9090000000000
  | 27 => 9210000000000
  | 29 => 9350000000000
  | 31 => 9350000000000
  | 33 => 9000000000000
  | 35 => 9000000000000
  | 37 => 9360000000000
  | 39 => 9000000000000
  | 41 => 9350000000000
  | 43 => 9350000000000
  | 45 => 9000000000000
  | 47 => 9350000000000
  | 49 => 9040000000000
  | 51 => 9000000000000
  | _ => 0

def slabs : ℕ → List (ℕ × ℕ)
  | 3 => [(10530000000000, 10599000000000), (10599000000000, 11129000000000), (11129000000000, 16059000000000), (16059000000000, 110000000000000)]
  | 5 => [(9530000000000, 9591000000000), (9591000000000, 10041000000000), (10041000000000, 13982000000000), (13982000000000, 110000000000000)]
  | 7 => [(9340000000000, 9394000000000), (9394000000000, 9787000000000), (9787000000000, 13120000000000), (13120000000000, 110000000000000)]
  | 9 => [(9430000000000, 9467000000000), (9467000000000, 9736000000000), (9736000000000, 11896000000000), (11896000000000, 51457000000000), (51457000000000, 110000000000000)]
  | 11 => [(9290000000000, 9355000000000), (9355000000000, 9829000000000), (9829000000000, 13979000000000), (13979000000000, 110000000000000)]
  | 13 => [(9290000000000, 9316000000000), (9316000000000, 9503000000000), (9503000000000, 10942000000000), (10942000000000, 30218000000000), (30218000000000, 110000000000000)]
  | 15 => [(9000000000000, 10209000000000), (10209000000000, 25102000000000), (25102000000000, 110000000000000)]
  | 17 => [(9310000000000, 9334000000000), (9334000000000, 9506000000000), (9506000000000, 10820000000000), (10820000000000, 27453000000000), (27453000000000, 110000000000000)]
  | 19 => [(9320000000000, 9347000000000), (9347000000000, 9540000000000), (9540000000000, 11028000000000), (11028000000000, 31336000000000), (31336000000000, 110000000000000)]
  | 21 => [(9000000000000, 10206000000000), (10206000000000, 25027000000000), (25027000000000, 110000000000000)]
  | 23 => [(9340000000000, 9396000000000), (9396000000000, 9802000000000), (9802000000000, 13242000000000), (13242000000000, 110000000000000)]
  | 25 => [(9090000000000, 9140000000000), (9140000000000, 9500000000000), (9500000000000, 12484000000000), (12484000000000, 91325000000000), (91325000000000, 110000000000000)]
  | 27 => [(9210000000000, 9243000000000), (9243000000000, 9479000000000), (9479000000000, 11331000000000), (11331000000000, 41089000000000), (41089000000000, 110000000000000)]
  | 29 => [(9350000000000, 9384000000000), (9384000000000, 9628000000000), (9628000000000, 11551000000000), (11551000000000, 43134000000000), (43134000000000, 110000000000000)]
  | 31 => [(9350000000000, 9369000000000), (9369000000000, 9505000000000), (9505000000000, 10526000000000), (10526000000000, 21855000000000), (21855000000000, 110000000000000)]
  | 33 => [(9000000000000, 9739000000000), (9739000000000, 17056000000000), (17056000000000, 110000000000000)]
  | 35 => [(9000000000000, 11786000000000), (11786000000000, 82420000000000), (82420000000000, 110000000000000)]
  | 37 => [(9360000000000, 9424000000000), (9424000000000, 9889000000000), (9889000000000, 13926000000000), (13926000000000, 110000000000000)]
  | 39 => [(9000000000000, 9554000000000), (9554000000000, 14590000000000), (14590000000000, 110000000000000)]
  | 41 => [(9350000000000, 9360000000000), (9360000000000, 9431000000000), (9431000000000, 9949000000000), (9949000000000, 14550000000000), (14550000000000, 110000000000000)]
  | 43 => [(9350000000000, 9368000000000), (9368000000000, 9496000000000), (9496000000000, 10453000000000), (10453000000000, 20762000000000), (20762000000000, 110000000000000)]
  | 45 => [(9000000000000, 11062000000000), (11062000000000, 48560000000000), (48560000000000, 110000000000000)]
  | 47 => [(9350000000000, 9391000000000), (9391000000000, 9686000000000), (9686000000000, 12059000000000), (12059000000000, 59152000000000), (59152000000000, 110000000000000)]
  | 49 => [(9040000000000, 9083000000000), (9083000000000, 9390000000000), (9390000000000, 11868000000000), (11868000000000, 64497000000000), (64497000000000, 110000000000000)]
  | 51 => [(9000000000000, 9304000000000), (9304000000000, 11766000000000), (11766000000000, 64525000000000), (64525000000000, 110000000000000)]
  | _ => []

set_option maxHeartbeats 0 in
theorem slabs_checked : ∀ q ∈ Mods, ∀ s ∈ slabs q, 9000000000000 ≤ s.1 ∧ checkSlabD s.1 s.2 q = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem slabs_cover {q n : ℕ} (hq : q ∈ Mods) (h : thr q ≤ n) (hh : n ≤ 110000000000000) :
    ∃ s ∈ slabs q, s.1 ≤ n ∧ n ≤ s.2 := by
  simp only [Mods, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 10530000000000 ≤ n at h
    by_cases u0 : n ≤ 10599000000000
    · exact ⟨(10530000000000, 10599000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 11129000000000
    · exact ⟨(10599000000000, 11129000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 16059000000000
    · exact ⟨(11129000000000, 16059000000000), by decide, by omega, by omega⟩
    exact ⟨(16059000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9530000000000 ≤ n at h
    by_cases u0 : n ≤ 9591000000000
    · exact ⟨(9530000000000, 9591000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10041000000000
    · exact ⟨(9591000000000, 10041000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 13982000000000
    · exact ⟨(10041000000000, 13982000000000), by decide, by omega, by omega⟩
    exact ⟨(13982000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9340000000000 ≤ n at h
    by_cases u0 : n ≤ 9394000000000
    · exact ⟨(9340000000000, 9394000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9787000000000
    · exact ⟨(9394000000000, 9787000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 13120000000000
    · exact ⟨(9787000000000, 13120000000000), by decide, by omega, by omega⟩
    exact ⟨(13120000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9430000000000 ≤ n at h
    by_cases u0 : n ≤ 9467000000000
    · exact ⟨(9430000000000, 9467000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9736000000000
    · exact ⟨(9467000000000, 9736000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 11896000000000
    · exact ⟨(9736000000000, 11896000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 51457000000000
    · exact ⟨(11896000000000, 51457000000000), by decide, by omega, by omega⟩
    exact ⟨(51457000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9290000000000 ≤ n at h
    by_cases u0 : n ≤ 9355000000000
    · exact ⟨(9290000000000, 9355000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9829000000000
    · exact ⟨(9355000000000, 9829000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 13979000000000
    · exact ⟨(9829000000000, 13979000000000), by decide, by omega, by omega⟩
    exact ⟨(13979000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9290000000000 ≤ n at h
    by_cases u0 : n ≤ 9316000000000
    · exact ⟨(9290000000000, 9316000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9503000000000
    · exact ⟨(9316000000000, 9503000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 10942000000000
    · exact ⟨(9503000000000, 10942000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 30218000000000
    · exact ⟨(10942000000000, 30218000000000), by decide, by omega, by omega⟩
    exact ⟨(30218000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 10209000000000
    · exact ⟨(9000000000000, 10209000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 25102000000000
    · exact ⟨(10209000000000, 25102000000000), by decide, by omega, by omega⟩
    exact ⟨(25102000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9310000000000 ≤ n at h
    by_cases u0 : n ≤ 9334000000000
    · exact ⟨(9310000000000, 9334000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9506000000000
    · exact ⟨(9334000000000, 9506000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 10820000000000
    · exact ⟨(9506000000000, 10820000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 27453000000000
    · exact ⟨(10820000000000, 27453000000000), by decide, by omega, by omega⟩
    exact ⟨(27453000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9320000000000 ≤ n at h
    by_cases u0 : n ≤ 9347000000000
    · exact ⟨(9320000000000, 9347000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9540000000000
    · exact ⟨(9347000000000, 9540000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 11028000000000
    · exact ⟨(9540000000000, 11028000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 31336000000000
    · exact ⟨(11028000000000, 31336000000000), by decide, by omega, by omega⟩
    exact ⟨(31336000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 10206000000000
    · exact ⟨(9000000000000, 10206000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 25027000000000
    · exact ⟨(10206000000000, 25027000000000), by decide, by omega, by omega⟩
    exact ⟨(25027000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9340000000000 ≤ n at h
    by_cases u0 : n ≤ 9396000000000
    · exact ⟨(9340000000000, 9396000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9802000000000
    · exact ⟨(9396000000000, 9802000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 13242000000000
    · exact ⟨(9802000000000, 13242000000000), by decide, by omega, by omega⟩
    exact ⟨(13242000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9090000000000 ≤ n at h
    by_cases u0 : n ≤ 9140000000000
    · exact ⟨(9090000000000, 9140000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9500000000000
    · exact ⟨(9140000000000, 9500000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 12484000000000
    · exact ⟨(9500000000000, 12484000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 91325000000000
    · exact ⟨(12484000000000, 91325000000000), by decide, by omega, by omega⟩
    exact ⟨(91325000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9210000000000 ≤ n at h
    by_cases u0 : n ≤ 9243000000000
    · exact ⟨(9210000000000, 9243000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9479000000000
    · exact ⟨(9243000000000, 9479000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 11331000000000
    · exact ⟨(9479000000000, 11331000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 41089000000000
    · exact ⟨(11331000000000, 41089000000000), by decide, by omega, by omega⟩
    exact ⟨(41089000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9384000000000
    · exact ⟨(9350000000000, 9384000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9628000000000
    · exact ⟨(9384000000000, 9628000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 11551000000000
    · exact ⟨(9628000000000, 11551000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 43134000000000
    · exact ⟨(11551000000000, 43134000000000), by decide, by omega, by omega⟩
    exact ⟨(43134000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9369000000000
    · exact ⟨(9350000000000, 9369000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9505000000000
    · exact ⟨(9369000000000, 9505000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 10526000000000
    · exact ⟨(9505000000000, 10526000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 21855000000000
    · exact ⟨(10526000000000, 21855000000000), by decide, by omega, by omega⟩
    exact ⟨(21855000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 9739000000000
    · exact ⟨(9000000000000, 9739000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 17056000000000
    · exact ⟨(9739000000000, 17056000000000), by decide, by omega, by omega⟩
    exact ⟨(17056000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 11786000000000
    · exact ⟨(9000000000000, 11786000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 82420000000000
    · exact ⟨(11786000000000, 82420000000000), by decide, by omega, by omega⟩
    exact ⟨(82420000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9360000000000 ≤ n at h
    by_cases u0 : n ≤ 9424000000000
    · exact ⟨(9360000000000, 9424000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9889000000000
    · exact ⟨(9424000000000, 9889000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 13926000000000
    · exact ⟨(9889000000000, 13926000000000), by decide, by omega, by omega⟩
    exact ⟨(13926000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 9554000000000
    · exact ⟨(9000000000000, 9554000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 14590000000000
    · exact ⟨(9554000000000, 14590000000000), by decide, by omega, by omega⟩
    exact ⟨(14590000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9360000000000
    · exact ⟨(9350000000000, 9360000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9431000000000
    · exact ⟨(9360000000000, 9431000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 9949000000000
    · exact ⟨(9431000000000, 9949000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 14550000000000
    · exact ⟨(9949000000000, 14550000000000), by decide, by omega, by omega⟩
    exact ⟨(14550000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9368000000000
    · exact ⟨(9350000000000, 9368000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9496000000000
    · exact ⟨(9368000000000, 9496000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 10453000000000
    · exact ⟨(9496000000000, 10453000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 20762000000000
    · exact ⟨(10453000000000, 20762000000000), by decide, by omega, by omega⟩
    exact ⟨(20762000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 11062000000000
    · exact ⟨(9000000000000, 11062000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 48560000000000
    · exact ⟨(11062000000000, 48560000000000), by decide, by omega, by omega⟩
    exact ⟨(48560000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9391000000000
    · exact ⟨(9350000000000, 9391000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9686000000000
    · exact ⟨(9391000000000, 9686000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 12059000000000
    · exact ⟨(9686000000000, 12059000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 59152000000000
    · exact ⟨(12059000000000, 59152000000000), by decide, by omega, by omega⟩
    exact ⟨(59152000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9040000000000 ≤ n at h
    by_cases u0 : n ≤ 9083000000000
    · exact ⟨(9040000000000, 9083000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9390000000000
    · exact ⟨(9083000000000, 9390000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 11868000000000
    · exact ⟨(9390000000000, 11868000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 64497000000000
    · exact ⟨(11868000000000, 64497000000000), by decide, by omega, by omega⟩
    exact ⟨(64497000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 9304000000000
    · exact ⟨(9000000000000, 9304000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 11766000000000
    · exact ⟨(9304000000000, 11766000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 64525000000000
    · exact ⟨(11766000000000, 64525000000000), by decide, by omega, by omega⟩
    exact ⟨(64525000000000, 110000000000000), by decide, by omega, by omega⟩

end SmallModAP.Slabs
