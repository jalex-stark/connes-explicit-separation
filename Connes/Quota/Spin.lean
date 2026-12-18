module

public import Connes.ResetMain

@[expose] public section
/-!
# Orthogonal aggregation of the reset pair

The commutator of two self-adjoint matrices is skew-adjoint.  Thus
the real and imaginary commutator terms have no cross term in the
squared Hilbert–Schmidt norm on self-adjoint tests. The finite
system below is exactly Reset.System from the enclosing project.
-/
namespace MIPStar.Connes.Quota

open ThomGame.Analysis Matrix Finset Reset
open scoped MatrixIndexCompat MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {m n l : ℕ} {H X : CMatrix m} {E D : Fin n → CMatrix m}

private theorem skew (h : IsSelfAdjoint H) (x : IsSelfAdjoint X) :
    IsSelfAdjoint (Complex.I • br H X) := by
  change star (Complex.I • br H X) = _
  rw [star_smul, Complex.star_def, Complex.conj_I, br, star_sub, StarMul.star_mul,
    StarMul.star_mul, h.star_eq, x.star_eq, neg_smul, ← smul_neg, neg_sub]

theorem pair [NeZero m] (h : matrixOpNorm H ≤ 1) (x : IsSelfAdjoint X) :
    hsNorm (br H X)^2 ≤ ∑ b, hsNorm (br (pairOf H h b).val X)^2 := by
  have e : br H X = br (realPart H) X + Complex.I • br (imaginaryPart H) X := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart H]
    simp only [br,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
    abel
  have t := hsNorm_selfAdjoint_add_I_smul_sq (skew (realPart H).property x)
    (skew (imaginaryPart H).property x)
  rw [← smul_add, ← e] at t
  simp only [hsNorm_smul,Complex.norm_I,one_mul] at t
  rw [t,Fintype.sum_bool]
  exact add_le_add
    (pow_le_pow_left₀ (hsNorm_nonneg _)
      (spin_lower (realPart H) ((realPart.norm_le H).trans h) X) 2)
    (pow_le_pow_left₀ (hsNorm_nonneg _)
      (spin_lower (imaginaryPart H) ((imaginaryPart.norm_le H).trans h) X) 2)

structure Spin (E D : Fin n → CMatrix m) (R : Fin l → UnitaryMatrix m) : Prop where
  reducing : ∀ i j, Commute (E i) (R j).val
  cost : ∀ X, matrixOpNorm X ≤ 1 →
    matrixCoordinateEnergy R X ≤ ∑ i, (normalizedTrace (D i)).re
  control : ∀ i (X : CMatrix m), 0 ≤ X → E i * X = X → 2 * X.rank ≤ (E i).rank →
    (normalizedTrace (D i * (X * X))).re ≤ 16 * matrixCoordinateEnergy R X

private theorem arithmetic {a b x t : ℝ} (p : 0 < a) (h : a*t ≤ 2*x)
    (g : x ≤ b) : t ≤ 16*((4*(a*2))⁻¹ * b) := by
  rw [← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h,g]

theorem spin [NeZero m] (S : System E D) : Spin E D S.tuple := by
  constructor
  · exact S.verified.reducing
  · intro X hx
    rw [S.energy,inv_mul_le_iff₀ (by positivity)]
    have p (s : S.Ω) : S.price s X ≤ 8 * ∑ i, (normalizedTrace (D i)).re :=
      (pair_cost (S.norm s) hx).trans_eq (by rw [S.cost])
    have he := sum_le_sum (s := univ) (fun s _ => p s)
    rw [sum_const,card_univ,nsmul_eq_mul] at he
    linarith only [he]
  intro i X x u r
  rw [S.energy]
  exact arithmetic (Nat.cast_pos.mpr Fintype.card_pos) (S.detect i X x u r)
    (sum_le_sum fun s _ => pair (S.norm s) x.isSelfAdjoint)

end
end MIPStar.Connes.Quota
