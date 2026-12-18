import Connes.MatrixSupport.Trace
import Connes.ResetLift
import Connes.GyzInterface

/-! RESET §3. Square-root defects multiplied by random corner unitaries.
A positive test with small support cannot retain more than half its
mean squared mass after this randomization. -/
namespace MIPStar.Connes.Reset
open MIPStar.Connes.MatrixSupport

open Matrix Finset AltPort
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {m : ℕ} {E D X : CMatrix m}

theorem supported (e : IsStarProjection E) (d : 0 ≤ D) (h : D ≤ E) :
    E * CFC.sqrt D = CFC.sqrt D ∧ CFC.sqrt D * E = CFC.sqrt D := by
  have p := star_left_conjugate_le_conjugate h (1-E)
  have z : CFC.sqrt D * (1-E) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    change star (CFC.sqrt D * (1-E)) * (CFC.sqrt D * (1-E)) = 0
    refine le_antisymm ?_ (star_mul_self_nonneg _)
    rw [StarMul.star_mul,(CFC.sqrt_nonneg D).isSelfAdjoint.star_eq,← mul_assoc,
      mul_assoc _ (CFC.sqrt D) (CFC.sqrt D),CFC.sqrt_mul_sqrt_self _ d]
    refine p.trans_eq ?_
    rw [mul_assoc,E_mul]
    exact mul_zero _
  rw [mul_sub,mul_one] at z
  have b := (sub_eq_zero.mp z).symm
  exact ⟨by simpa only [StarMul.star_mul,e.isSelfAdjoint.star_eq,
    (CFC.sqrt_nonneg D).isSelfAdjoint.star_eq] using congrArg star b,b⟩
where
  E_mul : E * (1-E) = 0 := by rw [mul_sub,mul_one,e.isIdempotentElem.eq,sub_self]

theorem gram (Q : CMatrix m) : (normalizedTrace (Qᴴ*Q)).re = hsNorm Q^2 := by
  rw [normalizedTrace,Complex.div_natCast_re]
  exact matrixTraceReal_gram m Q

theorem on_defect (d : 0 ≤ D) (x : 0 ≤ X) :
    (normalizedTrace (D * (X*X))).re = hsNorm (CFC.sqrt D * X)^2 := by
  rw [← gram,conjTranspose_mul,x.isSelfAdjoint.isHermitian.eq,
    (CFC.sqrt_nonneg D).isSelfAdjoint.isHermitian.eq,Matrix.mul_assoc X,
    ← Matrix.mul_assoc (CFC.sqrt D) (CFC.sqrt D),CFC.sqrt_mul_sqrt_self _ d,
    normalizedTrace,normalizedTrace,Matrix.trace_mul_comm X,Matrix.mul_assoc]

def br (W X : CMatrix m) := W * X - X * W

theorem lower (Q : CMatrix m) (p : IsStarProjection Q) (x : Q*X = X)
    (W : CMatrix m) :
    hsNorm (W*X)^2 ≤ hsNorm (Q*(W*X))^2 + hsNorm (br W X)^2 := by
  have g : star (Q*(W*X)) * ((1-Q)*(W*X)) = 0 := by
    rw [StarMul.star_mul,p.isSelfAdjoint.star_eq,← mul_assoc,
      mul_assoc _ Q (1-Q),mul_sub Q,mul_one,p.isIdempotentElem.eq,sub_self,
      mul_zero,zero_mul]
  have t := hsNorm_add_sq_of_gram_zero _ _ g
  rw [← Matrix.add_mul,add_sub_cancel,Matrix.one_mul] at t
  rw [t]
  have u := rectHSNorm_projection_mul_sq_le m p.one_sub (br W X)
  have a : (1-Q) * br W X = (1-Q)*(W*X) := by
    rw [br,Matrix.mul_sub,← Matrix.mul_assoc _ X,sub_mul 1 Q X,one_mul X,x,
      sub_self,Matrix.zero_mul,sub_zero]
  rw [a] at u
  exact add_le_add le_rfl u

theorem Pool.detect (F : Pool E) (e : IsStarProjection E) (d : 0 ≤ D) (h : D ≤ E)
    (x : 0 ≤ X) (u : E*X = X) (r : 2*X.rank ≤ E.rank) :
    Fintype.card F.Ω * (normalizedTrace (D * (X*X))).re ≤
      2 * ∑ s, hsNorm (br (F.V s * CFC.sqrt D) X)^2 := by
  let Q := matrixRealSupport X
  have p : IsStarProjection Q := matrixRealSupport_isStarProjection X
  have b := x.isSelfAdjoint.isHermitian
  have qx : Q * X = X := matrixRealSupport_mul b
  have qe : Q * E = Q := by
    have xe : X * E = X := by
      simpa only [StarMul.star_mul,x.isSelfAdjoint.star_eq,e.isSelfAdjoint.star_eq] using
        congrArg star u
    unfold Q
    rw [← matrixRealInv_mul b,Matrix.mul_assoc,xe]
  have qr : 2 * Q.rank ≤ E.rank := by
    apply le_trans _ r
    unfold Q
    rw [← matrixRealInv_mul b]
    exact Nat.mul_le_mul_left _ (Matrix.rank_mul_le_right _ _)
  let Y := CFC.sqrt D * X
  have y : E*Y = Y := by
    unfold Y
    rw [← Matrix.mul_assoc E (CFC.sqrt D),(supported e d h).1]
  have f (s : F.Ω) : hsNorm (F.V s * Y)^2 = hsNorm Y^2 := by
    rw [← gram,← gram,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (F.V s)ᴴ _,F.init,Matrix.mul_assoc,y]
  have l := F.half e p qe qr Y y
  have k (s : F.Ω) : hsNorm Y^2 ≤ hsNorm (Q * F.V s * Y)^2 +
      hsNorm (br (F.V s * CFC.sqrt D) X)^2 := by
    have t := lower Q p qx (F.V s * CFC.sqrt D)
    rw [Matrix.mul_assoc,f s,← Matrix.mul_assoc Q] at t
    exact t
  have t := sum_le_sum (s := univ) (fun s _ => k s)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at t
  rw [on_defect d x]
  change Fintype.card F.Ω * hsNorm Y^2 ≤ _
  linarith only [l,t]

#print axioms Pool.detect
end
end MIPStar.Connes.Reset
