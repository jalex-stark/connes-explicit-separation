module

public import Connes.RootCover.Sylvester

@[expose] public section
/-! A dual certificate for the energy of a square root. The
anticommutator is self-adjoint for the trace pairing. The positivity
of the cross term bounds the cost of the skew test. -/
namespace MIPStar.Connes.RootCover

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ} {D U E : CMatrix d}

open SmoothCover (test)

theorem trace_move (D E C : CMatrix d) (hd : IsSelfAdjoint D) :
    normalizedTrace (star E * (D*C+C*D)) =
      normalizedTrace (star (D*E+E*D) * C) := by
  rw [mul_add,normalizedTrace_add,star_add,star_mul,star_mul,hd.star_eq,add_mul,
    normalizedTrace_add,←mul_assoc,←mul_assoc (star E) C,normalizedTrace_mul_comm _ D,
    mul_assoc D (star E)]

theorem penalty (hd : 0 ≤ D) (he : star E = -E) :
    2 * (normalizedTrace (star E * E * (D*D))).re ≤ hsNorm (D*E+E*D)^2 := by
  have h₁ : normalizedTrace (star (D*E) * (D*E)) =
      normalizedTrace (star E * E * (D*D)) := by
    rw [star_mul,hd.isSelfAdjoint.star_eq,←mul_assoc,←mul_assoc,
      normalizedTrace_mul_comm _ E,←mul_assoc,←mul_assoc,
      show E*star E = star E*E by rw [he,neg_mul,mul_neg],mul_assoc _ D]
  have h₂ : normalizedTrace (star (E*D) * (E*D)) =
      normalizedTrace (star E * E * (D*D)) := by
    rw [star_mul,hd.isSelfAdjoint.star_eq,mul_assoc,normalizedTrace_mul_comm D]
    simp only [mul_assoc]
  have h₃ : normalizedTrace (star (D*E) * (E*D)) =
      normalizedTrace (star E * D * E * D) := by
    rw [star_mul,hd.isSelfAdjoint.star_eq,←mul_assoc]
  have h₄ : normalizedTrace (star (E*D) * (D*E)) =
      normalizedTrace (star E * D * E * D) := by
    rw [star_mul,hd.isSelfAdjoint.star_eq,mul_assoc,normalizedTrace_mul_comm D,←mul_assoc]
  have hp := (Complex.nonneg_iff.mp
    (normalizedTrace_mul_nonneg _ D (star_left_conjugate_nonneg hd E) hd)).1
  have h := congrArg Complex.re (normalizedTrace_gram (D*E+E*D))
  simp only [star_add,add_mul,mul_add,normalizedTrace_add,h₁,h₂,h₃,h₄,Complex.add_re,
    Complex.ofReal_re] at h
  linarith only [h,hp]

theorem doubled (U E X : CMatrix d) :
    test U (E+E) X = 2*(normalizedTrace (star E * (U*X-X*U))).re -
      2*(normalizedTrace (star E * E * X)).re := by
  simp only [test, star_add, add_mul, mul_add, normalizedTrace_add, Complex.add_re]
  ring

theorem test_root (hD : 0 ≤ D) (hu : IsSelfAdjoint U) :
    ∃ A : CMatrix d, star A = -A ∧
      hsNorm (U*CFC.sqrt D-CFC.sqrt D*U)^2 ≤ test U A D := by
  let X := CFC.sqrt D
  have hx : 0 ≤ X := CFC.sqrt_nonneg _
  have he : X*X = D := CFC.sqrt_mul_sqrt_self D hD
  obtain ⟨E,hs,h⟩ := sylvester hx hu
  have hh := penalty hx hs
  rw [h,he] at hh
  have hb : U*D - D*U = X*(U*X-X*U)+(U*X-X*U)*X := by
    rw [←he]
    noncomm_ring
  refine ⟨E+E,by rw [star_add,hs,neg_add],?_⟩
  rw [doubled,hb,trace_move X E _ hx.isSelfAdjoint,h,normalizedTrace_gram,Complex.ofReal_re]
  change hsNorm (U*X-X*U)^2 ≤ _
  linarith only [hh]

end
end MIPStar.Connes.RootCover
