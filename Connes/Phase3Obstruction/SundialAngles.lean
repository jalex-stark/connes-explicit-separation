import Connes.Phase3Obstruction.SundialMain

/-! Apply the anisotropic transfer from DawnAngles with the smaller charge for rightmost moves. Symmetrize the first and the three commuting pairs. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Crown Crown.Grid AltPort FiveSharp Weighted Accel ConnesSeven Residue Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Dawn (Prefix word chart lineY angle factor flatPrefix)
open Oriented (pairMeanEq pairPrice all)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
variable {d : ℕ} {c : Prefix d} {x y z : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {p : F → F → F → ℝ}

open Ember (transfer)

theorem initial (a : Near δ (x^19) 1) (b : Near δ (y^19) 1)
    (f₀ : ChartModel x y δ 0) (hx : matrixOpNorm X ≤ 1) :
    Dawn.angle x y X (76468/100000) (74154/100000) (1690000*δ^2) := by
  obtain ⟨z,h⟩ := f₀
  have t := transfer (arcBound a h) b hx (g:=49/64) (h:=49/64) (u:=1/39) (v:=1/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have t := array_gap (metric d) (chart (Dawn.head z y) y X)
      rw [(dot3 (metric d)).add',mul_add] at t
      exact t)
  dsimp only [Dawn.angle,Dawn.factor] at t ⊢
  linarith only [t,(metric d).pos (loss x X),(metric d).pos (loss y X),main₀ δ,sq_nonneg δ]

theorem mixed (a : Near δ (x^19) 1) (b : Near δ (y^19) 1)
    (f₀ : ChartModel x y δ 1) (hx : matrixOpNorm X ≤ 1) :
    Dawn.angle x y X (82906/100000) (62757/100000) (801000*δ^2) := by
  obtain ⟨z,h⟩ := f₀
  have t := transfer (arcBound a h) b hx (g:=830/1000) (h:=690/1000) (u:=1/15) (v:=1/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Dawn.grids (metric d) (chart (Dawn.head z y) y X))
  dsimp only [Dawn.angle,Dawn.factor] at t ⊢
  linarith only [t,(metric d).pos (loss x X),(metric d).pos (loss y X),main₁ δ,sq_nonneg δ]

theorem symmetric (a : Near δ (x^19) 1) (b : Near δ (y^19) 1) (p : Crown.Pair (3/8*δ) x y)
    (hx : matrixOpNorm X ≤ 1) :
    Dawn.angle x y X (75311/100000) (75311/100000) (1690000*δ^2) := by
  have m := initial a b (exactModel a b p) hx
  have n := initial b a (exactModel b a p.symm) hx
  dsimp only [Dawn.angle] at m n ⊢
  rw [add_comm (loss y X) (loss x X)] at n
  linarith only [m,n]

#print axioms symmetric
#print axioms mixed

end
end MIPStar.Connes.Phase3Obstruction.Sundial
