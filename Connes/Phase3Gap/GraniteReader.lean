import Connes.Phase3Gap.GraniteTerms
import Connes.Phase3Gap.Six

/-! A four-generator weighted obstruction with a common matching
price for only the four base generators. -/
namespace MIPStar.Connes.Phase3Gap.Granite
open Square Crest Crown Braid
noncomputable section
variable {d k r : ℕ} {Z T : Rect d k} {η : ℝ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

theorem lower (h : 48664/100000 ≤ size Z) :
    119201/100000 ≤ size (Cyclic.State Z) := by
  apply (sq_le_sq₀ (by norm_num) (AltPort.rectHSNorm_nonneg _ _)).mp
  rw [Cyclic.State,Six.mass]
  exact le_trans (by norm_num : ((119201:ℝ)/100000)^2 ≤ 6*(48664/100000)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2) (by norm_num))

theorem recoverPoint {X : Fin 20 → U d} {Y : Fin 20 → U k} (p : 0 ≤ η)
    (m : ∀ i, Moves Z η (LaneBraid.fee i) (X i) (Y i))
    (h : RillBraid.Inputs (Bound Z η) X (-1))
    (z : 48664/100000 ≤ size Z) (q : 2397*η ≤ tiny r) : Point.Witness (tiny r) := by
  have v := GraniteFlags.flags m p h
  have u := GraniteFlags.trip p (GraniteFlags.pair p v.toLarge)
  have y := recover p v m
  have g := rows m p
  have l := lower z
  have e := mul_le_mul_of_nonneg_right l (tiny_pos r).le
  apply Point.normalize (η:=η) (J:=4056) (by linarith only [l]) (messages g p) (terms p g u y)
  · linarith only [e,q,p]
  · push_cast
    linarith only [e,q,p]

theorem sharp (s : Attempt Frame.table T η) (ht : size T = 1)
    (q : 2397*η ≤ tiny r) : Point.Witness (tiny r) := by
  apply recoverPoint s.pos (LaneBraid.mirror_all s) (RillBraid.small s) _ q
  have a : 1/2 ≤ size s.Z+32*η := s.frame.concentrated ht
  linarith only [a,q,tiny_one r]

#print axioms recoverPoint
#print axioms sharp
end
end MIPStar.Connes.Phase3Gap.Granite
