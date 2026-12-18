import Connes.MatrixSupport.Units
import Connes.Padding.Residual
import Connes.ShortPad.Units

/-! A large arbitrary complement is harmless because the physical
copy meets it in very little trace. -/
/- Adapted locally from Padding.Residual for the shorter high classes. -/
namespace MIPStar.Connes.ShortPad
open MIPStar.Connes.MatrixSupport

open Padding (size size_pos Column Big slot gram full away L basic lift pull push crop pull_lift
  lift_mul lift_star lift_proj small lift_norm pull_norm original lift_trace lift_hs cross split pull_error)
open Bands (mass subtract)
open Matrix AltPort ShortBand Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable {t : Data m I} (a : t.Anchor)

def rest := 1 - ∑ i, unit a i i

theorem rest_projection : IsStarProjection (rest a) :=
  (matrixUnitSpan_diagonal_projection _ _ (unit_zero a) (unit_mul a) (unit_star a)).one_sub

theorem crop_rest : pull (rest a) = 1 - ∑ i, a.entry i i := by
  have h : pull (1 : Big m t.S) = 1 := by rw [crop, Matrix.mul_one,basic]
  simp only [rest,map_sub,h,map_sum,crop_unit]

theorem mass_rest : mass (pull (rest a)) ≤ 2*t.retained + t.loss := by
  have hl : mass (1-t.sub) = t.loss := rfl
  have h (i : t.S) : mass (t.block i)-mass (a.entry i i) ≤ 2*(t.rad i*mass (t.block i)) := by
    unfold Data.Anchor.entry
    linarith only [(a.link i).last (t.small i)]
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib,←Finset.mul_sum] at hs
  rw [subtract,Data.sub,Padding.mass_sum] at hl
  rw [crop_rest,subtract,Padding.mass_sum]
  change _ ≤ 2 * (∑ i : t.S, t.rad i * mass (t.block i)) + t.loss
  linarith only [hl,hs]

theorem rest_bound : rectHSNorm m ((base t)ᴴ * rest a) ≤ Real.sqrt (2*t.retained + t.loss) := by
  apply Real.le_sqrt_of_sq_le
  rw [← rectHSNorm_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose,←matrixTraceReal_gram,conjTranspose_mul,
    conjTranspose_conjTranspose,←Matrix.star_eq_conjTranspose (rest a),
    (rest_projection a).isSelfAdjoint.star_eq,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (rest a) (rest a), (rest_projection a).isIdempotentElem.eq,original]
  exact mass_rest a

theorem crop_span {A : Big m t.S} (ha : A ∈ matrixUnitSpan (unit a)) :
    pull A ∈ matrixUnitSpan a.entry := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro Z ⟨⟨i,j⟩,rfl⟩
    change pull (unit a i j) ∈ _
    rw [crop_unit]
    exact matrixUnitSpan_unit_mem _ i j
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro X Y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c X _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

theorem decompose {Z : Big m t.S} (hz : Z ∈ algebra a) :
    pull Z - pull (rest a * Z) ∈ matrixUnitSpan a.entry := by
  obtain ⟨A,ha,B,⟨hb,_⟩,rfl⟩ :=
    (mem_matrixUnitCompletionAlgebra_iff _ _ (unit_zero a) (unit_mul a) (unit_star a) _).mp hz
  have hr : rest a * A = 0 := by
    rw [rest,Matrix.sub_mul,Matrix.one_mul,
      (matrixUnitSpan_diagonal_identity _ _ (unit_zero a) (unit_mul a) ha).1,sub_self]
  change rest a * B = B at hb
  rw [Matrix.mul_add,hr,hb,zero_add,map_add,add_sub_cancel_right]
  exact crop_span a ha

theorem residual {Z : Big m t.S} (hz : matrixOpNorm Z ≤ 1) :
    hsNorm (pull (rest a * Z)) ≤ Real.sqrt (2*t.retained + t.loss) := by
  rw [← rectHSNorm_eq_hsNorm,crop,←Matrix.mul_assoc]
  exact (small.right m).trans (((Move.small_op hz).right m).trans (rest_bound a))

end
end MIPStar.Connes.ShortPad
