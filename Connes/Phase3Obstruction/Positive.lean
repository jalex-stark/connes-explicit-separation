import Connes.Phase3Obstruction.Exchange

/-!
For a positive input the two terms in the conjugation difference
have nonpositive cross term. Bound the squared displacement by
twice the linear price on a positive contraction.
-/
namespace MIPStar.Connes.Phase3Obstruction.Positive
open AltPort Crown Crown.Grid Weighted FiveSharp Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
variable {d : ℕ} {X : CMatrix d}

theorem negativeCross (x y : UnitaryMatrix d) (hp : 0 ≤ X) :
    (metric d).dot (y.val*X*star (x.val-y.val)) ((x.val-y.val)*X*star x.val) ≤ 0 := by
  let D := x.val-y.val
  let Z := star x.val*D
  have hm : star y.val*D = -star Z := by
    unfold Z D
    rw [star_mul,star_sub,star_star,mul_sub,sub_mul,x.prop.1,y.prop.1,neg_sub]
  have h := (Complex.nonneg_iff.mp
    (normalizedTrace_mul_nonneg (Z*X*star Z) X (star_right_conjugate_nonneg hp Z) hp)).1
  rw [metric_complex,star_mul,star_star,star_mul,hp.isSelfAdjoint.star_eq]
  change (normalizedTrace (D*(X*star y.val)*(D*X*star x.val))).re ≤ 0
  rw [← mul_assoc _ (D*X) _,normalizedTrace_mul_comm]
  have t : star x.val*(D*(X*star y.val)*(D*X)) = 0 - Z*X*star Z*X := by
    rw [← mul_assoc (star x.val),← mul_assoc (star x.val) D]
    change Z*(X*star y.val)*(D*X) = _
    rw [mul_assoc Z,mul_assoc X,← mul_assoc (star y.val),hm]
    simp only [zero_sub,neg_mul,mul_neg,mul_assoc]
  rw [t,normalizedTrace_sub,normalizedTrace_zero,Complex.sub_re,Complex.zero_re]
  linarith only [h]

theorem negativeSum {A B : CMatrix d} {u r : ℝ}
    (a : hsNorm A = u) (b : hsNorm B = u) (t : (metric d).dot B A ≤ 0)
    (h : u^2 ≤ r) : hsNorm (A+B)^2 ≤ 2*r := by
  rw [←metric_self,(metric d).add,(metric d).add',(metric d).add',
    (metric d).flip A B,metric_self,metric_self,a,b]
  linarith only [t,h]

theorem conjugation (x y : UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    hsNorm (act x X - act y X)^2 ≤ 2 * price x y X := by
  let D := x.val-y.val
  let A := D*X*star x.val
  let B := y.val*X*star D
  have h : act x X - act y X = A+B := by
    change x.val*X*star x.val - y.val*X*star y.val = _
    simp only [A,B,D,sub_mul,star_sub,mul_sub]
    abel
  have a : hsNorm A = hsNorm (D*X) := hsNorm_mul_unitary (D*X) x⁻¹
  have b : hsNorm B = hsNorm (D*X) := by
    unfold B
    rw [mul_assoc,hsNorm_unitary_mul]
    have k : X*star D = star (D*X) := by rw [star_mul,hp.isSelfAdjoint.star_eq]
    rw [k,Matrix.star_eq_conjTranspose,hsNorm_conjTranspose]
  rw [h]
  exact negativeSum a b (negativeCross x y hp) (sq_le_price x y hp hu)

#print axioms conjugation
end MIPStar.Connes.Phase3Obstruction.Positive
