module

public import Connes.FoldBack.Plain

@[expose] public section
/-!
# Two uncompressed maps along the projection sequence

The forward map is Fᵏ J. Its trace adjoint is J Tᵏ. Despite the
intermediate threshold operations there will be just one final
compression, to the initial block.
-/
namespace MIPStar.Connes.OnePull
open ThomGame.Analysis Ramp
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable (c : Channel U β) (j : ℕ) {X Y P : CMatrix d}

def up : ℕ → CMatrix d →ₗ[ℂ] CMatrix d
  | 0 => c.symm
  | k+1 => c.F.comp (up k)

def down : ℕ → CMatrix d →ₗ[ℂ] CMatrix d
  | 0 => c.symm
  | k+1 => (down k).comp c.T

theorem pairing (X Y : CMatrix d) :
    normalizedTrace (X * up c j Y) = normalizedTrace (down c j X * Y) := by
  induction j generalizing X with
  | zero => rw [up,down,c.symm_flip,normalizedTrace_mul_comm]
  | succ j ih => rw [up,down,LinearMap.comp_apply,LinearMap.comp_apply,c.pairing,ih]

theorem law : Gauge.Preserves (down c j) := by
  induction j with
  | zero => exact Gauge.symmetric c
  | succ j ih =>
    refine ⟨?_,fun _ h => ih.pos _ (c.pos' _ h),fun X => (ih.trace _).trans (c.trace' X)⟩
    rw [down,LinearMap.comp_apply,c.unital',ih.unit]

theorem plain (X : CMatrix d) :
    FoldBack.plain c j X = c.symm (down c j X) := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih => rw [FoldBack.plain,down,LinearMap.comp_apply,ih]

def back (P : CMatrix d) : CMatrix d →ₗ[ℂ] CMatrix d where
  toFun X := P * down c j X * P
  map_add' X Y := by rw [map_add,mul_add,add_mul]
  map_smul' r X := by rw [map_smul,mul_smul_comm,smul_mul_assoc]; rfl

theorem back_eq (P X : CMatrix d) : back c j P X = P * down c j X * P := rfl

theorem back_pos (hp : IsStarProjection P) (hx : 0 ≤ X) : 0 ≤ back c j P X :=
  FineCut.sandwich_pos hp ((law c j).pos _ hx)

theorem back_le (hp : IsStarProjection P) (hx : X ≤ 1) : back c j P X ≤ P := by
  have h := (law c j).pos _ (sub_nonneg.mpr hx)
  rw [map_sub,(law c j).unit,sub_nonneg] at h
  exact FineCut.sandwich_le hp h

theorem back_trace (hp : IsStarProjection P) (hx : 0 ≤ X) :
    (normalizedTrace (back c j P X)).re ≤ (normalizedTrace X).re := by
  have ht := normalizedTrace_mul_re_mono ((law c j).pos _ hx) hp.le_one
  rw [mul_one,(law c j).trace] at ht
  rw [back_eq,normalizedTrace_mul_comm _ P,←mul_assoc,hp.isIdempotentElem.eq,
    normalizedTrace_mul_comm P]
  exact ht

end
end MIPStar.Connes.OnePull
