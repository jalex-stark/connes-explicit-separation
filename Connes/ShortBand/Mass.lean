import Connes.MatrixSupport.Rectangles
import Connes.ShortBand.Interface

/-! Weighted rectangle sums for contractions. -/
namespace MIPStar.Connes.ShortBand.Data
open MIPStar.Connes.MatrixSupport

open AltPort Finset
open Bands (mass mass_pos)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable (t : Data m I) {X : CMatrix m}

abbrev box (X : CMatrix m) (i j : t.S) := t.block i * X * t.block j

theorem proj (i : t.S) : IsStarProjection (t.block i) := t.projection _

theorem orth : Pairwise (fun i j => t.block i * t.block j = 0) :=
  fun _ _ h => t.orthogonal (fun he => h (Subtype.ext he))

theorem sub_proj : IsStarProjection t.sub :=
  matrixOrthogonalSum_projection t.block t.proj t.orth

theorem retained_pos : 0 ≤ t.retained :=
  sum_nonneg fun i _ => mul_nonneg (t.rad_pos i).le (mass_pos (t.proj i).nonneg)

theorem loss_pos : 0 ≤ t.loss := mass_pos t.sub_proj.one_sub.nonneg

theorem price : t.retained + t.loss/32 ≤ t.budget := t.cost

theorem cost_pos : 0 ≤ t.budget := by
  linarith only [t.retained_pos,t.loss_pos,t.price]

theorem retained_cost : t.retained ≤ t.budget := by
  linarith only [t.loss_pos,t.price]

theorem left (X : CMatrix m) (i j : t.S) : t.block i * t.box X i j = t.box X i j := by
  rw [box,← mul_assoc,← mul_assoc,(t.proj i).isIdempotentElem.eq]

theorem right (X : CMatrix m) (i j : t.S) : t.box X i j * t.block j = t.box X i j := by
  rw [box,mul_assoc,(t.proj j).isIdempotentElem.eq]

theorem row (hx : matrixOpNorm X ≤ 1) (i : t.S) :
    (∑ j : t.S, hsNorm (t.box X i j)^2) ≤ mass (t.block i) := by
  have he := matrixOrthogonalRectangles_sum_hsNorm_sq_right t.E
    (fun j => t.block i * X * t.E j) t.projection t.orthogonal
    (fun j => by rw [mul_assoc,(t.projection j).isIdempotentElem.eq])
  rw [← Finset.mul_sum,t.sum_one,mul_one] at he
  rw [sum_coe_sort t.S (fun j => hsNorm (t.block i * X * t.E j)^2)]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)).trans ?_
  rw [←he,mass,← hsNorm_projection_sq (t.proj i)]
  exact pow_le_pow_left₀ (hsNorm_nonneg _) ((hsNorm_mul_le_right _ _).trans
    (mul_le_of_le_one_right (hsNorm_nonneg _) hx)) 2

theorem column (hx : matrixOpNorm X ≤ 1) (j : t.S) :
    (∑ i : t.S, hsNorm (t.box X i j)^2) ≤ mass (t.block j) := by
  have he := matrixOrthogonalRectangles_sum_hsNorm_sq t.E
    (fun i => t.E i * X * t.block j) t.projection t.orthogonal
    (fun i => by rw [← mul_assoc,← mul_assoc,(t.projection i).isIdempotentElem.eq])
  rw [← Finset.sum_mul,← Finset.sum_mul,t.sum_one,one_mul] at he
  rw [sum_coe_sort t.S (fun i => hsNorm (t.E i * X * t.block j)^2)]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)).trans ?_
  rw [←he,mass,← hsNorm_projection_sq (t.proj j)]
  exact pow_le_pow_left₀ (hsNorm_nonneg _) ((hsNorm_mul_le_left _ _).trans
    (mul_le_of_le_one_left (hsNorm_nonneg _) hx)) 2

theorem weighted_sum (hx : matrixOpNorm X ≤ 1) :
    (∑ i, ∑ j, (t.rad i+t.rad j)*hsNorm (t.box X i j)^2) ≤ 2*t.retained := by
  simp only [add_mul,sum_add_distrib]
  rw [sum_comm (f := fun i j => t.rad j*hsNorm (t.box X i j)^2),two_mul]
  simp only [← Finset.mul_sum]
  exact add_le_add
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (t.row hx i) (t.rad_pos i).le))
    (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (t.column hx j) (t.rad_pos j).le))

end
end MIPStar.Connes.ShortBand.Data
