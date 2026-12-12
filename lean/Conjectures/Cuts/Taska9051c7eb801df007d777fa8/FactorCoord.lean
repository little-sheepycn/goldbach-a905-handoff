import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.AlgebraAll

namespace SmallModAP.FactorCyclo30
open PrimePowerAP SmallModAP.Group30 SmallModAP.Cyclo30 SmallModAP.Plans30

def seqGate (prev x : ℕ) : ℕ :=
  if Nat.beq prev 0 then x else x

theorem seqGate_eq (prev x : ℕ) : seqGate prev x = x := by
  unfold seqGate
  split_ifs <;> rfl

noncomputable def combineCoord30 {q d : ℕ}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q) (k : ℕ) (ps : List ℕ) (r : ℕ) : ℕ :=
  let h := Group30.size q
  let w := bits30 q k
  let M := planOf hq hd
  let pos := IntegerMixer.sumWords (M.up r) (IntegerMachine.read ps) M.samples 0
  let neg := IntegerMixer.sumWords (M.down r) (IntegerMachine.read ps) M.samples 0
  (TraceMachine.difference (M.den * h) w pos neg) / M.den

noncomputable def fromCoordProds30 {q d a b : ℕ} {p1 p2 : Bool}
    {hp1 : ValidParity (s1 q) p1} {hp2 : ValidParity (s2 q) p2}
    (hq : SmallModAP.Good q) (hd : d ∣ s3 q)
    (u : Layer30 (table30 hq p1 p2 hp1 hp2 hd) a)
    (v : Layer30 (table30 hq p1 p2 hp1 hp2 hd) b)
    (sq : Bool) (hsq : sq = true → FactorBasis.extend u.data = FactorBasis.extend v.data)
    (ps : List ℕ)
    (hps : ∀ t, t < (planOf hq hd).samples → IntegerMachine.read ps t = sampleProd30 hq hd u v sq t)
    (cs : List ℕ)
    (hcs : ∀ r : Fin d.totient, IntegerMachine.read cs r.val = combineCoord30 hq hd (a + b) ps r.val) :
    Layer30 (table30 hq p1 p2 hp1 hp2 hd) (a + b) where
  data r := IntegerMachine.read cs r.val
  valid r := by
    have hbase := (fromSampleProds30 hq hd u v sq hsq ps hps
      (combineSamples30 hq hd (a + b) ps) rfl).valid r
    have heq : IntegerMachine.read cs r.val =
        IntegerMachine.read (combineSamples30 hq hd (a + b) ps) r.val := by
      rw [hcs r, combineSamples30, read_listFin _ r]
      rfl
    rw [heq]
    exact hbase

end SmallModAP.FactorCyclo30
