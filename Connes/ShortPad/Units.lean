import Connes.MatrixSupport.Units
import Connes.ShortPad.Isometry

/-! Exact matrix units in the enlarged ambient space. -/
/- Adapted locally from Padding.Units for the shorter high classes. -/
namespace MIPStar.Connes.ShortPad
open MIPStar.Connes.MatrixSupport

open Padding (size size_pos Column Big slot gram full away L basic lift pull push crop pull_lift
  lift_mul lift_star lift_proj small lift_norm pull_norm original lift_trace lift_hs cross split pull_error)
open Bands (mass subtract)
open Matrix AltPort ShortBand
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable {t : Data m I} (a : t.Anchor)

def unit (i j : t.S) := iso a i * star (iso a j)

theorem unit_support (i j : t.S) :
    room t i * unit a i j = unit a i j ∧ unit a i j * room t j = unit a i j :=
  matrixIsometryUnit_support (room t) (iso a) (room_projection t) (room_iso a) i j

theorem unit_zero (i j : t.S) (h : a.o i ≠ a.o j) : unit a i j = 0 := by
  apply matrixIsometryUnit_zero_of_initial_orthogonal (lift_proj (a.source j))
    (src_iso a i) (src_iso a j)
  rw [←lift_mul,t.orth h,map_zero]

theorem unit_mul (i j k l : t.S) (h : a.o i = a.o j) :
    unit a i j * unit a k l = if j = k then unit a i l else 0 :=
  matrixIsometryUnit_mul (room t) (fun i => lift (a.src i)) (iso a)
    (room_projection t) (room_orthogonal t) (room_iso a) (src_iso a) (iso_gram a)
    i j k l (congrArg (fun u => lift (t.block u)) h)

theorem unit_star (i j : t.S) : star (unit a i j) = unit a j i :=
  matrixIsometryUnit_star (iso a) i j

theorem unit_eq (i j : t.S) : unit a i j = column a i * (column a j)ᴴ := by
  rw [unit,iso,iso,Matrix.star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    ←Matrix.mul_assoc,Matrix.mul_assoc _ _ (base t),basic,Matrix.mul_one]

theorem crop_unit (i j : t.S) : pull (unit a i j) = a.entry i j := by
  rw [unit_eq]
  change (base t)ᴴ * (column a i * (column a j)ᴴ) * base t = _
  rw [←Matrix.mul_assoc,crop_column,Matrix.mul_assoc,
    ←conjTranspose_conjTranspose (base t),←conjTranspose_mul,crop_column]
  rfl

theorem unit_mass {i j : t.S} (h : a.o i = a.o j) :
    rectHSNorm m (unit a i j)^2 = mass (a.src i) := by
  have hv : a.src i = a.src j := congrArg t.block h
  rw [← matrixTraceReal_gram,unit_eq,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, Matrix.mul_assoc (column a j) _ (column a i),gram_column,
    hv,src_column,matrixTraceReal_mul_comm,gram_column,original]

def algebra : StarSubalgebra ℂ (Big m t.S) :=
  matrixUnitCompletionAlgebra a.o (unit a) (unit_zero a) (unit_mul a) (unit_star a)

theorem unit_mem (i j : t.S) : unit a i j ∈ algebra a :=
  matrixUnitCompletionAlgebra_unit_mem _ _ _ _ _ _ _

end
end MIPStar.Connes.ShortPad
