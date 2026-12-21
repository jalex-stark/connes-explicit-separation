import Deprecated.Connes.Phase3Weft.Specialize

/-! An unrounded specialization of the existing three readings. -/
namespace MIPStar.Connes.Phase3Weft.RadiusCosts
open Square Crown Tradeoff Phase3Gap
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem folded : ExactReading Fold65.table (64/31*6016) := by
  intro d k r T ε s ht q
  exact s.direct_witness Fold65.Fine.direct ht
    (by linarith only [q,s.pos,tiny_one r]) (tiny_pos r).le q

theorem braided : ExactReading Braid.Frame.table 98640000 := by
  intro d k r T ε s ht q
  have m := FlowBraid.mirror_all s
  have p := FlowBraid.charge_pos s
  have z := s.frame.origin_large ht (by linarith only [q,s.pos,tiny_one r])
  apply Dual.braid m p (ThinBraid.small s) z
  push_cast
  linarith only [q,s.pos]

open BlockBias in
theorem saberCost : ExactReading Saber.table 95136768000000 := by
  intro d k r T ε s ht q
  have m := FlowSaber.mirror_all s
  have p := FlowSaber.charge_pos s
  have z := s.frame.origin_large ht (by linarith only [q,s.pos,tiny_one r])
  obtain ⟨S,hs,u,v⟩ := Recenter.restore_cycle m p (ThinSaber.small s)
    (by linarith only [z])
  have z' : 31/64 ≤ size (echo S) := by rw [echo_size hs]; norm_num
  apply Dual.saber u (Sectors.fee_nonneg p) v z'
  unfold Sectors.fee
  push_cast
  linarith only [q,s.pos]

#print axioms folded
#print axioms braided
#print axioms saberCost
end MIPStar.Connes.Phase3Weft.RadiusCosts
