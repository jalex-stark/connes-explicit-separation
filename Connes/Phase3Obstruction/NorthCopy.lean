import Connes.Phase3Obstruction.FlintResult
import Connes.Phase3Obstruction.CompassCost

/-! A conjugation of the reference section is exact on its second
letter. Cancel the initial power in the section before comparing
the two endpoints. This allows signed short powers even after changing
the first letter. -/
namespace MIPStar.Connes.Phase3Obstruction.North
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
open Atlas (Section Replica complement)
open Model (conjugateMul)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y z l m r : UnitaryMatrix d} {α β δ μ o : ℝ}

theorem powers (p : WeightedNear D α x z) (u : disp x D ≤ β) (n : ℕ) :
    WeightedNear D ((n:ℝ)*(α+2*β)) (x^n) (z^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul];exact .refl _ _
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    exact (ih.mul p).mono (by linarith only [u])

theorem cross (p : WeightedNear D δ x z) (u : disp x D ≤ μ) (v : disp y D ≤ μ) :
    WeightedNear D (2*δ+6*μ) (ck x y) (ck z y) := by
  have t := ((p.right y).trans (show WeightedNear D δ (z*y) (ck z y*(y*x)) from
    by simpa only [←mul_assoc,show ck z y*y*z=z*y by unfold ck;group] using
      (p.symm.left y).left (ck z y))).right (y*x)⁻¹
  rw [mul_inv_cancel_right,disp_inv] at t
  exact t.mono (by linarith only [u,v,disp_mul y x D])

theorem digit (p : WeightedNear D δ x z) (u : disp x D ≤ μ) (v : disp y D ≤ μ) (k : F) :
    WeightedNear D (k.val*(2*δ+14*μ)) (ck x y^k.val) (ck z y^k.val) := by
  have h : disp (ck x y) D ≤ 4*μ := (disp_ck _ _ _).trans (by linarith only [u,v])
  exact (powers (cross p u v) h k.val).mono (le_of_eq (by ring))

theorem signed (p : WeightedNear D δ x z) (u : disp x D ≤ μ) (a : WeightedNear D o (x^19) 1)
    (b : WeightedNear D (o+2*μ) (z^19) 1) (n : F) :
    WeightedNear D (9*δ+2*o+38*μ) (x^n.val) (z^n.val) := by
  have g : 0 ≤ μ := (disp_pos _ _).trans u
  have m (i : F) (h : i.val ≤ 9) :
      WeightedNear D (9*(δ+2*μ)) (x^i.val) (z^i.val) :=
    (powers p u i.val).mono (mul_le_mul_of_nonneg_right
      (by exact_mod_cast h) (by linarith only [g,p.pos]))
  by_cases hn : n.val ≤ 9
  · exact (m n hn).mono (by linarith only [g,a.pos])
  have h : (-n).val ≤ 9 := by
    rw [ZMod.neg_val,if_neg (by intro w;subst n;norm_num at hn)]
    omega
  have v := (disp_pow x (-n).val D).trans
    (mul_le_mul (show (↑((-n).val):ℝ) ≤ 9 by exact_mod_cast h) u
      (disp_pos _ _) (by norm_num))
  exact ((complement a n).trans (((m (-n) h).inv).trans (complement b n).symm)).mono
    (by linarith only [v])

#print axioms digit
#print axioms signed
end
end MIPStar.Connes.Phase3Obstruction.North
