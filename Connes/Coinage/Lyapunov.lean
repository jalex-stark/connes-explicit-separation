import Connes.MatrixSupport.Trace
import Connes.Occupied.Coverage

/-! Test a Lyapunov inequality on the positive spectral subspace of
the excess. Both mixed terms have nonnegative trace there. -/
namespace MIPStar.Connes.Coinage
open MIPStar.Connes.MatrixSupport
open AltPort
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d : ℕ} [NeZero d] {A B V : CMatrix d} {t a r : ℝ}

theorem closed (ha : IsSelfAdjoint A) (ht : (normalizedTrace A⁺).re ≤ 0) : A ≤ 0 := by
  let X := CFC.sqrt A⁺
  have hp : 0 ≤ X := CFC.sqrt_nonneg _
  have he : X * X = A⁺ := CFC.sqrt_mul_sqrt_self _ (CFC.posPart_nonneg A)
  have hn := congrArg Complex.re (normalizedTrace_gram X)
  rw [hp.isSelfAdjoint.star_eq,he,Complex.ofReal_re] at hn
  have hz : hsNorm X = 0 := by nlinarith only [hn,ht]
  rw [(hsNorm_eq_zero_iff _).mp hz,zero_mul] at he
  exact (CFC.posPart_eq_zero_iff _ ha).mp he.symm

theorem order (hv : 0 ≤ V) (hb : 0 ≤ B) (ha : 0 < a) (ht : 0 ≤ t) (hr : r ≤ a*t)
    (h : a • V + B*V + V*B ≤ r • (1:CMatrix d)) :
    V ≤ t • (1:CMatrix d) := by
  let A := V - t • (1:CMatrix d)
  let Q := matrixSpectralCut A 0
  have had : IsSelfAdjoint A := hv.isSelfAdjoint.sub (smul_nonneg ht zero_le_one).isSelfAdjoint
  have hp : IsStarProjection Q := matrixSpectralCut_isStarProjection had.isHermitian _
  have he : A*Q = A⁺ := matrix_mul_spectralCut_zero had.isHermitian
  have he' : Q*A = A⁺ := by
    have hz := congrArg star he
    rwa [star_mul,hp.isSelfAdjoint.star_eq,had.star_eq,(CFC.posPart_nonneg A).isSelfAdjoint.star_eq] at hz
  have hq : 0 ≤ V*Q := by
    have hz : A*Q+t • Q = V*Q := by rw [show A = _ from rfl,sub_mul,smul_mul_assoc,one_mul,sub_add_cancel]
    rw [←hz,he]
    exact add_nonneg (CFC.posPart_nonneg _) (smul_nonneg ht hp.nonneg)
  have hq' : 0 ≤ Q*V := by
    have hz : Q*A+t • Q = Q*V := by rw [show A = _ from rfl,mul_sub,mul_smul_comm,mul_one,sub_add_cancel]
    rw [←hz,he']
    exact add_nonneg (CFC.posPart_nonneg _) (smul_nonneg ht hp.nonneg)
  have h₁ := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ hq hb)).1
  have h₂ := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ hq' hb)).1
  have h₃ := (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ hp.nonneg)).1
  have hl := normalizedTrace_mul_re_mono hp.nonneg h
  rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_one,normalizedTrace_add,
    normalizedTrace_add,Complex.add_re,Complex.add_re,normalizedTrace_real_smul,
    normalizedTrace_real_smul,←mul_assoc Q V B,normalizedTrace_mul_comm Q (B*V),
    mul_assoc,normalizedTrace_mul_comm B,normalizedTrace_mul_comm Q V] at hl
  apply sub_nonpos.mp
  refine closed had ?_
  rw [← he,show A = _ from rfl,sub_mul,smul_mul_assoc,one_mul,normalizedTrace_sub,
    Complex.sub_re,normalizedTrace_real_smul]
  apply nonpos_of_mul_nonpos_right _ ha
  linarith only [hl,h₁,h₂,mul_le_mul_of_nonneg_right hr h₃]

end
end MIPStar.Connes.Coinage
