import Connes.Phase3Obstruction.LensFrame

/-! Choose the corner unitary as a completed polar. Its error against
arbitrary contraction tests is controlled by the trace of the positive
defect, hence by half the squared displacement. -/
namespace MIPStar.Connes.Phase3Obstruction.Lens
open AltPort Crown Weighted FiveSharp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} {F : Matrix (Fin d) (Fin P.rank) ℂ}
  {x : UnitaryMatrix d} {y : UnitaryMatrix P.rank} {α k : ℝ}

local notation "tr" => matrixTraceReal 1
local notation "hs" => rectHSNorm 1

structure Match (P : CMatrix d) (F : Matrix (Fin d) (Fin P.rank) ℂ)
    (x : UnitaryMatrix d) (y : UnitaryMatrix P.rank) (α k : ℝ) : Prop where
  frame : Frame P F
  pos : 0 ≤ α
  edge : disp x P ≤ α * hsNorm P
  close : Lift F x y α
  test : ∀ T : CMatrix P.rank, ‖T‖ ≤ 1 →
    |tr (T * (y.val - cut F x))| ≤ (α^2+k)/4 * P.rank

theorem Frame.outside (g : Frame P F) (h : disp x P ≤ α * hsNorm P) :
    2 * hs (leak P F x)^2 ≤ α^2 * P.rank := by
  rw [← g.count]
  rw [disp_eq] at h
  have e := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (raw_corner g.proj h) 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at e
  exact e

theorem polar (g : Frame P F) (p : 0 ≤ α) (h : disp x P ≤ α * hsNorm P) :
    ∃ y, Match P F x y α (α^2) := by
  let A := cut F x
  have one : IsStarProjection (1 : CMatrix P.rank) := IsStarProjection.one _
  obtain ⟨V,l,r,w⟩ := exists_matrixPolar_completion (X:=A) one one rfl
    (Matrix.mul_one _) (Matrix.one_mul _)
  let y : UnitaryMatrix P.rank := ⟨V,l,r⟩
  have u : Aᴴ * A ≤ 1 := g.gram_le x
  have v : 0 ≤ 1 - matrixRectAbs A :=
    sub_nonneg.mpr (matrixRectAbs_le_one_of_gram_le_one u)
  have a := matrixTraceReal_mono 1 (matrixRectAbs_ge_gram_of_gram_le_one u)
  have e := g.outside h
  rw [g.outer] at e
  change 2 * (P.rank - tr (Aᴴ * A)) ≤ _ at e
  refine ⟨y,g,p,h,?_,?_⟩
  · change hs (x.val*F - F*V) ≤ α * Real.sqrt P.rank
    apply le_of_sq_le_sq _ (by positivity)
    have j : (F*V)ᴴ * (x.val * F) = matrixRectAbs A := by
      rw [conjTranspose_mul,Matrix.mul_assoc]
      exact w
    have b : (F*V)ᴴ * (F*V) = 1 := by
      rw [conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Fᴴ F,g.iso,Matrix.one_mul,l]
    rw [rectHSNorm_sub_comm,rectHSNorm_sub_sq,b,g.unitary,j,Frame.mass,mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [a,e]
  · intro T hT
    have c := dual v (prod hT (unit y))
    have b : V * (1 - matrixRectAbs A) = V - A := by
      rw [Matrix.mul_sub,Matrix.mul_one,← w,← Matrix.mul_assoc,r,Matrix.one_mul]
    change |tr (T * (V-A))| ≤ _
    rw [Matrix.mul_assoc, show y.val = V by rfl,b,matrixTraceReal_sub,Frame.mass] at c
    linarith only [c,a,e]

#print axioms polar
end
end MIPStar.Connes.Phase3Obstruction.Lens
