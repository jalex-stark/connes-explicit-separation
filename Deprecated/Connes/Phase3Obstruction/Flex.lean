import Connes.Phase3Obstruction.Flex
import Deprecated.Connes.Phase3Obstruction.Arcs
import Deprecated.Connes.SkewHeat

/-! Declarations formerly in `Connes.Phase3Obstruction.Flex` that no main theorem uses. -/

/-!
Keep the translation cost as a function of the power in SkewWalk
and SkewMeasure. Taking the mean first saves a factor on both
axes of the finite grid, uniformly in the section point.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Skew (account spread)
noncomputable section
set_option maxHeartbeats 600000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}

theorem freeWalk (p : Clean δ a b) (n i j k : F) :
    Near ((99 * arc n + 199)*δ) (section19 a b i j k*a^n.val)
        (section19 a b (i+n) j (k-n*j)) ∧
    Near ((37 * arc n + 1)*δ) (section19 a b i j k*b^n.val)
        (section19 a b i (j+n) k) := by
  by_cases hn : n.val ≤ 9
  · have u := Skew.walk p n.val i j k
    rw [ZMod.natCast_zmod_val] at u
    rw [arc,min_eq_left (by omega)]
    exact ⟨u.1.mono (mul_le_mul_of_nonneg_right (by
      linarith only [spread j k (k-n*j)]) p.ox.pos),u.2.mono (by linarith only [p.ox.pos])⟩
  have t := (Skew.walk p (-n).val (i+n) j (k-n*j)).1.symm.right (a^(-n).val)⁻¹
  have h := (Skew.walk p (-n).val i (j+n) k).2.symm.right (b^(-n).val)⁻¹
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right, neg_mul, sub_neg_eq_add, sub_add_cancel,
    mul_inv_cancel_right] at t
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right, mul_inv_cancel_right] at h
  have neg : (-n).val = 19-n.val := by
    rw [ZMod.neg_val,if_neg (by intro z; subst n; norm_num at hn)]
  rw [arc,min_eq_right (by omega),← neg]
  exact ⟨(((complement p.ox n).left _).trans t).mono (by
      linarith only [mul_le_mul_of_nonneg_right (spread j (k-n*j) k) p.ox.pos]),
    (((complement p.oy n).left _).trans h).mono (le_of_eq (by ring))⟩

theorem flexWalk (p : Clean δ a b) (u : Near (2*δ) x a) (v : Near (2*δ) y b) (n i j k : F) :
    Near (feeX n*δ/2) (section19 a b i j k*x^n.val)
        (section19 a b (i+n) j (k-n*j)) ∧
    Near (feeY n*δ/2) (section19 a b i j k*y^n.val)
        (section19 a b i (j+n) k) := by
  have h := freeWalk p n i j k
  have w := mul_le_mul_of_nonneg_right (val_bound n) p.ox.pos
  unfold feeX feeY
  exact ⟨(((u.pow n.val).left _).trans h.1).mono (by linarith only [w]),
    (((v.pow n.val).left _).trans h.2).mono (by linarith only [w])⟩

theorem fees :
    avg feeX ≤ 1408 ∧ avg feeY ≤ 425 ∧
    avg (fun n => feeX n ^ 2) ≤ 2*1080^2 ∧ avg (fun n => feeY n ^ 2) ≤ 2*340^2 := by
  have a : ∑ i, arc i = 90 := by unfold arc; norm_cast
  have b : ∑ i, arc i ^ 2 = 570 := by unfold arc; norm_cast
  have e (p q : ℝ) (n : F) : (p * arc n + q)^2 = p^2*arc n^2 + 2*p*q*arc n + q^2 := by ring
  simp only [feeX,feeY,Crown.Grid.avg_eq,e,sum_add_distrib,← mul_sum,a,b,sum_const,card_univ,
    show Fintype.card F = 19 by decide,nsmul_eq_mul]
  norm_num

#print axioms freeWalk
#print axioms fees
end
end MIPStar.Connes.Phase3Obstruction
