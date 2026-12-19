import Connes.Phase3Gap.Six
import Connes.Phase3Gap.EstuaryTerms

/-! Send just four letters and the quantitative relators through
the two lifts after passage to a common sector. -/
namespace MIPStar.Connes.Phase3Gap.Estuary
open Square Crown Crest BlockBias AltPort
noncomputable section
variable {d k r : ℕ} {ε η : ℝ} {T Z : Rect d k}
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

theorem convert {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Moves Z η (LaneSaber.fee i) (X i) (Y i)) (p : 0 ≤ η)
    (g : RillSaber.Inputs (Bound Z η) X (-1))
    (z : 499/1000 ≤ size Z) (q : 834098*η ≤ tiny r) : Point.Witness (tiny r) := by
  obtain ⟨S,hs,a,⟨B,u⟩,v⟩ := EstuarySector.whole m p g z
  have b := EstuaryMerge.merge m p g hs a v
  have h := EstuaryTurn.result m p g hs a v
  unfold Cyclic.TestCore at h
  rw [show (60084:ℝ) = ((60084:ℕ):ℝ) by norm_num,← Fare.rescale] at h
  have c := EstuaryFlags.trip p (EstuaryFlags.pair p b)
  have step := Estuary.rows u p
  have n : 153/125 ≤ size (Cyclic.State (echo S)) := by
    apply (sq_le_sq₀ (by norm_num) (rectHSNorm_nonneg _ _)).mp
    rw [Cyclic.State,Six.mass,echo_size hs]
    norm_num
  have e := mul_le_mul_of_nonneg_right n (tiny_pos r).le
  apply Point.normalize (η:=η) (J:=480672) (by linarith only [n]) (messages step p) (terms p step c h (power (X:=Saber.lampFree X)))
  · linarith only [e,q,p]
  · push_cast
    linarith only [e,q,p]

theorem sharp (s : Attempt Saber.table T ε) (ht : size T = 1)
    (q : 834098*ε ≤ tiny r) : Point.Witness (tiny r) := by
  have z : 499/1000 ≤ size s.Z := by
    have a : 1/2 ≤ size s.Z+32*ε := s.frame.concentrated ht
    linarith only [a,q,s.pos,tiny_one r]
  exact convert (LaneSaber.mirror_all s) s.pos (RillSaber.small s) z q

#print axioms convert
#print axioms sharp
end
end MIPStar.Connes.Phase3Gap.Estuary
