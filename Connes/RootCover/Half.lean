import Connes.MatrixSupport.Trace
import Connes.RootCover.Cap
import Connes.Refine.Mass
import Connes.GyzInterface

/-!
# A one-sided trace estimate at half coverage

Compare half the original effect to the new projection. The missing
trace is then quadratic in the lost square-root columns. A full unit
of coverage would require the stronger control of cross terms.
-/
namespace MIPStar.Connes.RootCover
open MIPStar.Connes.MatrixSupport

open AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ} {D U E : CMatrix d}

open Refine (cap cap_pos)
variable {P F : CMatrix d} {s : ℝ}

theorem half_shift (hd : 0 ≤ D) (hd1 : D ≤ 1) (hp : IsStarProjection P) :
    (1/2:ℝ) • D - P ≤ (1-P)*D*(1-P) := by
  have hk := star_left_conjugate_le_conjugate hd1 P
  rw [hp.isSelfAdjoint.star_eq,mul_one,hp.isIdempotentElem.eq] at hk
  have hl := star_left_conjugate_nonneg hd (1-P-P)
  rw [star_sub,star_sub,star_one,hp.isSelfAdjoint.star_eq] at hl
  apply sub_nonneg.mp
  rw [show (1-P)*D*(1-P) - ((1/2:ℝ) • D - P) =
      (1/2:ℝ) • ((1-P-P)*D*(1-P-P)) + (P-P*D*P) by
        simp only [mul_sub,sub_mul,one_mul,mul_one]
        module]
  exact add_nonneg (smul_nonneg (by norm_num) hl) (sub_nonneg.mpr hk)

theorem deficit (hd : 0 ≤ D) (hd1 : D ≤ 1) (hp : IsStarProjection P) :
    (normalizedTrace ((1/2:ℝ) • D-P)⁺).re ≤ (normalizedTrace (D*(1-P))).re := by
  have h := star_left_conjugate_nonneg hd (1-P)
  rw [hp.one_sub.isSelfAdjoint.star_eq] at h
  have ha := (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hd).isSelfAdjoint
  have hh := normalizedTrace_posPart_mono (ha.sub hp.isSelfAdjoint) h.isSelfAdjoint
    (half_shift hd hd1 hp)
  rw [(CFC.posPart_eq_self _).mpr h,normalizedTrace_mul_comm _ (1-P),
    ←mul_assoc,hp.one_sub.isIdempotentElem.eq,normalizedTrace_mul_comm] at hh
  exact hh

end
end MIPStar.Connes.RootCover
