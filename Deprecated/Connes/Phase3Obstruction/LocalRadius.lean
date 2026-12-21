import Deprecated.Connes.Phase3Obstruction.Distance
import Deprecated.Connes.Phase3Obstruction.Start

/-! At a weighted point the orders of a,b,c are paid tests.
The two conjugates cost one additional rotation displacement.
This dependence can be absorbed into the original coordinate energy.
The scalar radius is the shorter-arc estimate used by HeatCircle. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted FiveSharp Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Base d} {X : CMatrix d} {q : ℝ}

theorem localRadius (x : UnitaryMatrix d) (X : CMatrix d) (i : F) :
    disp (x^i.val) X ≤ (min i.val (19-i.val):ℕ) * disp x X + disp (x^19) X := by
  rcases le_total i.val (19-i.val) with lo|hi
  · rw [min_eq_left lo]
    exact (disp_pow x _ X).trans (le_add_of_nonneg_right (disp_pos _ _))
  rw [min_eq_right hi]
  have hb : i.val ≤ 19 := (ZMod.val_lt i).le
  have eq : x^19*(x^(19-i.val))⁻¹ = x^i.val := by
    apply mul_inv_eq_iff_eq_mul.mpr
    rw [← pow_add,Nat.add_sub_of_le hb]
  have t := disp_mul (x^19) (x^(19-i.val))⁻¹ X
  rw [eq,disp_inv] at t
  linarith only [t,disp_pow x (19-i.val) X]

theorem localSum (x : UnitaryMatrix d) (X : CMatrix d) :
    (∑ i : F, disp (x^i.val) X ^ 2) ≤ 760 * disp x X ^ 2 + 76 * disp (x^19) X ^ 2 := by
  let l (i : F) : ℝ := (min i.val (19-i.val) : ℕ)
  have sum : ∑ i, (l i)^2 = 570 := by unfold l; norm_cast
  have a (i : F) : disp (x^i.val) X^2 ≤ l i^2*((4/3)*disp x X^2) + 4*disp (x^19) X^2 := by
    have t : disp (x^i.val) X ≤ l i * disp x X + disp (x^19) X := localRadius x X i
    linarith only [pow_le_pow_left₀ (disp_pos _ _) t 2,sq_nonneg (l i * disp x X - 3*disp (x^19) X)]
  have z := sum_le_sum (s:=univ) (fun i _ => a i)
  rw [sum_add_distrib,← sum_mul,sum,sum_const,card_univ,show Fintype.card F = 19 by decide,
    nsmul_eq_mul,Nat.cast_ofNat] at z
  linarith only [z]

theorem localPower (h : Passed X (8*q) (targetTest B)) (hx : IsSelfAdjoint X) :
    cost B.powers X ≤ 2 * (20 * cost B.H X + disp B.r X ^ 2) + 700*q^2 := by
  have ord (x : UnitaryMatrix d) (e : WeightedNear X (8*q) (x^19) 1) : disp (x^19) X ≤ 16*q := by
    have v := (show Pass X (8*q) (x^19,1) from e).disp hx
    change disp (x^19) X ≤ disp 1 X + 2*(8*q) at v
    rw [disp_one] at v
    linarith only [v]
  have a := ord B.a (h 0)
  have b := ord B.b (h 1)
  have c := ord B.c (h 2)
  have u : disp (B.d1^19) X ≤ 2*disp B.r X + 16*q := by
    rw [Base.d1,← ad_pow]
    exact (ad_disp _ _ _).trans (add_le_add le_rfl c)
  have v : disp (B.e^19) X ≤ 2*disp B.r X + 16*q := by
    rw [Base.e,← ad_pow]
    apply (ad_disp _ _ _).trans
    rw [disp_inv]
    exact add_le_add le_rfl c
  have m : (∑ i, disp (B.H i ^ 19) X ^ 2) ≤ 10*disp B.r X ^ 2 + 3328*q^2 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    change disp (B.a^19) X^2 + (disp (B.b^19) X^2 + (disp (B.c^19) X^2 +
      (disp (B.d1^19) X^2 + disp (B.e^19) X^2))) ≤ _
    linarith only [pow_le_pow_left₀ (disp_pos _ _) a 2,pow_le_pow_left₀ (disp_pos _ _) b 2,
      pow_le_pow_left₀ (disp_pos _ _) c 2,pow_le_pow_left₀ (disp_pos _ _) u 2,
      pow_le_pow_left₀ (disp_pos _ _) v 2,sq_nonneg (disp B.r X - 32*q)]
  have t := sum_le_sum (s:=univ) (fun i _ => localSum (B.H i) X)
  rw [← B.sum_pow (fun z => disp z X ^ 2),sum_add_distrib,← mul_sum,← mul_sum,cost_sum,
    cost_sum] at t
  norm_num only [Nat.cast_ofNat] at t
  linarith only [t,m,sq_nonneg q]

#print axioms localPower
end MIPStar.Connes.Phase3Obstruction
