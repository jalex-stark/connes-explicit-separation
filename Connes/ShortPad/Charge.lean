import Connes.MatrixSupport.Rectangles
import Connes.ShortPad.Units

/-! Sum the cost of adjoining coordinates using the same block
weights as the original physical span approximation. -/
/- Adapted locally from Padding.Charge for the shorter high classes. -/
namespace MIPStar.Connes.ShortPad
open MIPStar.Connes.MatrixSupport

open Padding (size size_pos Column Big slot gram full away L basic lift pull push crop pull_lift
  lift_mul lift_star lift_proj small lift_norm pull_norm original lift_trace lift_hs cross split pull_error)
open Bands (mass subtract)
open Matrix AltPort ShortBand Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable {t : Data m I} (a : t.Anchor)

def extra (i j : t.S) := unit a i j - lift (a.entry i j)

theorem extra_support (i j : t.S) :
    room t i * extra a i j = extra a i j ∧ extra a i j * room t j = extra a i j := by
  have h : lift (J := t.S) (a.entry i j) * room t j = lift (a.entry i j) := by
    have k := room_lift t j (a.entry j i) (a.support j i).1
    have he : star (a.entry j i) = a.entry i j := matrixIsometryUnit_star a.x j i
    simpa only [StarMul.star_mul,(room_projection t j).isSelfAdjoint.star_eq,←lift_star,he]
      using congrArg star k
  rw [extra,Matrix.mul_sub,Matrix.sub_mul,(unit_support a i j).1,(unit_support a i j).2,
    room_lift _ _ _ (a.support i j).1,h]
  exact ⟨rfl,rfl⟩

theorem extra_bound (i j : t.S) :
    rectHSNorm m (extra a i j)^2 ≤ 4*(t.rad i+t.rad j)*hsNorm (a.entry i j)^2 := by
  by_cases h : a.o i = a.o j
  · have hh := split (unit a i j)
    rw [crop_unit,unit_mass a h] at hh
    rw [extra,hh]
    have he := mul_le_mul_of_nonneg_left (a.half h)
      (add_nonneg (t.rad_pos i).le (t.rad_pos j).le)
    linarith only [a.full h,he]
  rw [extra,unit_zero a _ _ h,a.disjoint h,map_zero,sub_zero]
  simp

theorem scaled_extra (i j : t.S) (z : ℂ) :
    rectHSNorm m (z • extra a i j)^2 ≤
      4*((t.rad i+t.rad j)*hsNorm (z • a.entry i j)^2) := by
  rw [rectHSNorm_smul,hsNorm_smul,mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (extra_bound a i j) (sq_nonneg ‖z‖)).trans_eq ?_
  ring

theorem parseval (t : Data m I) (X : t.S → t.S → Big m t.S)
    (hl : ∀ i j, room t i * X i j = X i j) (hr : ∀ i j, X i j * room t j = X i j) :
    rectHSNorm m (∑ i, ∑ j, X i j)^2 = ∑ i, ∑ j, rectHSNorm m (X i j)^2 := by
  letI : NeZero (size m t.S) := size_pos
  have hs (Y : Big m t.S) :
      rectHSNorm m Y^2 = ((size m t.S:ℝ)/m)*hsNorm Y^2 := by
    rw [Move.renorm_sq (d := size m t.S),rectHSNorm_eq_hsNorm]
  simp only [hs,← Finset.mul_sum]
  rw [matrixRectangles_sum_hsNorm_sq (room t) (room t) X (room_projection t)
    (room_projection t) (room_orthogonal t) (room_orthogonal t) hl hr]

theorem extra_sum (z : t.S → t.S → ℂ)
    (hz : (∑ i, ∑ j, (t.rad i+t.rad j)*hsNorm (z i j • a.entry i j)^2) ≤ 2*t.retained) :
    rectHSNorm m (∑ i, ∑ j, z i j • extra a i j)^2 ≤ 8*t.retained := by
  rw [parseval t (fun i j => z i j • extra a i j)
    (fun i j => by rw [Matrix.mul_smul,(extra_support a i j).1])
    (fun i j => by rw [Matrix.smul_mul,(extra_support a i j).2])]
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    scaled_extra a i j (z i j)
  simp only [← Finset.mul_sum] at he
  linarith only [he,hz]

end
end MIPStar.Connes.ShortPad
