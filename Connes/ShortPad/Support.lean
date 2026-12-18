module

public import Connes.Padding.Metric
public import Connes.ShortBand.Global

@[expose] public section
/-!
# Orthogonal ambient spaces for the retained blocks

Each supporting projection is the original block together with
the entire spare copy assigned to that block.
-/
/- Adapted locally from Padding.Support for the shorter high classes. -/
namespace MIPStar.Connes.ShortPad

open Padding (size size_pos Column Big slot gram full away L basic lift pull push crop pull_lift
  lift_mul lift_star lift_proj small lift_norm pull_norm original lift_trace lift_hs cross split pull_error)
open Bands (mass subtract)
open Matrix ThomGame.Analysis ShortBand
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

abbrev base (t : Data m I) := L m t.S
abbrev spare {t : Data m I} (i : t.S) : Column m t.S := slot (some i)

variable (t : Data m I)

def room (i : t.S) : Big m t.S :=
  lift (t.block i) + spare i * (spare i)ᴴ

theorem spare_full (i : t.S) : (spare i)ᴴ * spare i = 1 := full _

theorem orth₁ (i : t.S) : (base t)ᴴ * spare i = 0 := away (by simp)
theorem orth₂ (i : t.S) : (spare i)ᴴ * base t = 0 := away (by simp)
theorem orth₃ (i j : t.S) (h : i ≠ j) : (spare i)ᴴ * spare j = 0 := away (by simpa)

theorem room_base (i : t.S) : room t i * base t = base t * t.block i := by
  change (base t * t.block i * (base t)ᴴ + spare i * (spare i)ᴴ) * base t = _
  rw [Matrix.add_mul,Matrix.mul_assoc _ (base t)ᴴ,basic,Matrix.mul_one,
    Matrix.mul_assoc _ (spare i)ᴴ,orth₂,Matrix.mul_zero,add_zero]

theorem room_spare (i : t.S) : room t i * spare i = spare i := by
  change (base t * t.block i * (base t)ᴴ + spare i * (spare i)ᴴ) * spare i = _
  rw [Matrix.add_mul,Matrix.mul_assoc _ (base t)ᴴ,orth₁,Matrix.mul_zero,
    Matrix.mul_assoc _ (spare i)ᴴ,spare_full,Matrix.mul_one,zero_add]

theorem room_other (i j : t.S) (h : i ≠ j) : room t i * spare j = 0 := by
  change (base t * t.block i * (base t)ᴴ + spare i * (spare i)ᴴ) * spare j = _
  rw [Matrix.add_mul,Matrix.mul_assoc _ (base t)ᴴ,orth₁,Matrix.mul_zero,
    Matrix.mul_assoc _ (spare i)ᴴ,orth₃ t i j h,Matrix.mul_zero,zero_add]

theorem room_projection (i : t.S) : IsStarProjection (room t i) := by
  refine ⟨?_,?_⟩
  · change room t i * (base t * t.block i * (base t)ᴴ + spare i * (spare i)ᴴ) = _
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,room_base,
      Matrix.mul_assoc (base t) (t.block i),(t.proj i).isIdempotentElem.eq,
      ← Matrix.mul_assoc (room t i),room_spare]
    rfl
  · change star (room t i) = _
    rw [room,star_add,← lift_star,(t.proj i).isSelfAdjoint.star_eq,
      Matrix.star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]

theorem room_orthogonal : Pairwise (fun i j => room t i * room t j = 0) := by
  intro i j h
  change room t i * (base t * t.block j * (base t)ᴴ + spare j * (spare j)ᴴ) = _
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,room_base,
    Matrix.mul_assoc (base t) (t.block i),t.orth h,Matrix.mul_zero,Matrix.zero_mul,
    ← Matrix.mul_assoc (room t i),room_other t i j h,Matrix.zero_mul,zero_add]

theorem room_lift (i : t.S) (X : CMatrix m) (h : t.block i * X = X) :
    room t i * lift X = lift X := by
  change room t i * (base t * X * (base t)ᴴ) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,room_base,Matrix.mul_assoc (base t) (t.block i),h]
  rfl

end
end MIPStar.Connes.ShortPad
