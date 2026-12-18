import Connes.MatrixSupport.Trace
import Connes.RootCover.Energy
import Connes.GyzInterface

/-!
# Cancellation in a resolvent column

At A=λI+S+tF, D=A⁻¹, write C=[U,D], B=[U,F] with U a symmetry.
The dissipation formula of Gao–Yu–Zhi gives

    φ′ = −2 Re τ(B*CF) − τ((CF)* A (CF)).

The first term is *exactly* the cross term of the squared A-norm
of [U,DF]=CF+DB. Thus the entire weighted norm can be paid from
the input commutator and the potential drop.
-/
namespace MIPStar.Connes.RootFlux
open MIPStar.Connes.MatrixSupport
open AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ} {A D F U X : CMatrix d} {lam : ℝ}

def gram (A X : CMatrix d) := (normalizedTrace (star X * A * X)).re

theorem lower (hl : lam • (1:CMatrix d) ≤ A) (X : CMatrix d) :
    lam * hsNorm X^2 ≤ gram A X := by
  have ht := normalizedTrace_re_mono (star_right_conjugate_le_conjugate hl (star X))
  rwa [star_star,mul_smul_comm,smul_mul_assoc,mul_one,normalizedTrace_real_smul,
    normalizedTrace_gram,Complex.ofReal_re] at ht

theorem upper (hl : A ≤ lam • (1:CMatrix d)) (X : CMatrix d) :
    gram A X ≤ lam * hsNorm X^2 := by
  have ht := normalizedTrace_re_mono (star_right_conjugate_le_conjugate hl (star X))
  rwa [star_star,mul_smul_comm,smul_mul_assoc,mul_one,normalizedTrace_real_smul,
    normalizedTrace_gram,Complex.ofReal_re] at ht

theorem expand (hd : IsSelfAdjoint D) (he : A*D = 1) (X Y : CMatrix d) :
    gram A (X+D*Y) = gram A X + 2*(normalizedTrace (star Y * X)).re + gram D Y := by
  have hr := mul_eq_one_comm.mp he
  have h₁ : star X * A * (D*Y) = star X * Y := by rw [mul_assoc,←mul_assoc A,he,one_mul]
  have h₂ : star (D*Y) * A = star Y := by rw [star_mul,hd.star_eq,mul_assoc,hr,mul_one]
  have h₃ : (normalizedTrace (star X * Y)).re = (normalizedTrace (star Y * X)).re := by
    rw [←Complex.conj_re (normalizedTrace (star X * Y)),←Complex.star_def,
      ←normalizedTrace_star,star_mul,star_star]
  simp only [gram,star_add,add_mul,mul_add,h₁,h₂,normalizedTrace_add,Complex.add_re,h₃,mul_assoc]
  ring

theorem conjugate (ha : 0 ≤ A) (hu : IsSelfAdjoint U) (huu : U*U = 1)
    (X : CMatrix d) :
    hsNorm (CFC.sqrt (U*A*U)*(U*X))^2 = gram A X := by
  have hb : 0 ≤ U*A*U := by
    simpa only [hu.star_eq] using star_right_conjugate_nonneg ha U
  have e : star (U*X) * (U*A*U) * (U*X) = star X * A * X := by
    rw [star_mul,hu.star_eq,mul_assoc (star X),←mul_assoc U (U*A),
      ←mul_assoc U U,huu,one_mul,mul_assoc,mul_assoc A,←mul_assoc U U,huu,one_mul,mul_assoc]
  unfold gram
  rw [←e,←matrix_sqrt_left_gram hb,normalizedTrace_gram,Complex.ofReal_re]

theorem balance (ha : 0 ≤ A) (hd : IsSelfAdjoint D) (he : A*D=1) (hf : IsStarProjection F)
    (hu : IsSelfAdjoint U) (huu : U*U=1) :
    gram A (U*(D*F)-D*F*U) +
      (-(normalizedTrace (star (U*F-F*U) * (U*D-D*U))).re -
        hsNorm (CFC.sqrt (U*A*U) * (D-U*D*U) * F)^2) = gram D (U*F-F*U) := by
  have hh := normalizedTrace_skew_offDiagonal_pairing hf.isSelfAdjoint
    (matrix_commutator_star hu hf.isSelfAdjoint) (matrix_commutator_star hu hd)
    (matrix_projection_commutator_offDiagonal hf.isIdempotentElem.eq)
  have hf' : U*(D*F)-D*F*U = (U*D-D*U)*F + D*(U*F-F*U) := by noncomm_ring
  have he' : (D-U*D*U)*F = U*((U*D-D*U)*F) := by
    rw [←mul_assoc U (U*D-D*U),mul_sub U,←mul_assoc U U,huu,one_mul,←mul_assoc U D]
  rw [hf',expand hd he,hh,mul_assoc (CFC.sqrt _) _ F,he',conjugate ha hu huu]
  ring

theorem differential (ha : 0 ≤ A) (hd : IsSelfAdjoint D) (he : A*D=1)
    (hf : IsStarProjection F) (hu : IsSelfAdjoint U) (huu : U*U=1)
    (hl : lam • (1:CMatrix d) ≤ A) (hb : D ≤ lam⁻¹ • (1:CMatrix d)) :
    lam * hsNorm (U*(D*F)-D*F*U)^2 +
      (-(normalizedTrace (star (U*F-F*U) * (U*D-D*U))).re -
        hsNorm (CFC.sqrt (U*A*U) * (D-U*D*U) * F)^2) ≤
      lam⁻¹ * hsNorm (U*F-F*U)^2 :=
  (add_le_add (lower hl _) le_rfl).trans ((balance ha hd he hf hu huu).le.trans (upper hb _))

end
end MIPStar.Connes.RootFlux
