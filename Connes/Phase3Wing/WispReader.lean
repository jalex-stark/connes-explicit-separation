import Connes.Phase3Wing.WispTerms
import Connes.Phase3Gap.Six

/-! A four-generator weighted obstruction with a common matching
price for only the four base generators. -/
namespace MIPStar.Connes.Phase3Wing.Wisp
open Phase3Gap
open Square Crest Crown Twine
noncomputable section
variable {d k r : ℕ} {Z T : Rect d k} {η : ℝ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

theorem lower (h : 99/200 ≤ size Z) :
    1211/1000 ≤ size (Cyclic.State Z) := by
  apply (sq_le_sq₀ (by norm_num) (AltPort.rectHSNorm_nonneg _ _)).mp
  rw [Cyclic.State,Six.mass]
  exact le_trans (by norm_num : ((1211:ℝ)/1000)^2 ≤ 6*(99/200)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2) (by norm_num))

theorem recoverPoint {X : Fin 20 → U d} {Y : Fin 20 → U k} (p : 0 ≤ η)
    (m : ∀ i, Moves Z η (RushWing.fee i) (X i) (Y i))
    (h : RushWing.Inputs (Bound Z η) X (-1))
    (z : 99/200 ≤ size Z) (q : 7000*η ≤ tiny r) : Point.Witness (tiny r) := by
  have v := WispFlags.flags m p h
  have u := WispFlags.trip p (WispFlags.pair p v.toLarge)
  have y := recover p v m
  have g := rows m p
  have l := lower z
  have e := mul_le_mul_of_nonneg_right l (tiny_pos r).le
  apply Point.normalize (η:=η) (J:=12033) (by linarith only [l]) (messages g p) (terms p g u y)
  · linarith only [e,q,p]
  · push_cast
    linarith only [e,q,p]

theorem sharp (s : Attempt Frame.table T η) (ht : size T = 1)
    (q : 7000*η ≤ tiny r) : Point.Witness (tiny r) := by
  apply recoverPoint s.pos (RushWing.mirror_all s) (RushWing.small s) _ q
  have a : 1/2 ≤ size s.Z+32*η := s.frame.concentrated ht
  linarith only [a,q,tiny_one r]

#print axioms recoverPoint
#print axioms sharp
end
end MIPStar.Connes.Phase3Wing.Wisp
