import Connes.Phase3Obstruction.SundialRefined

/-! Measure the noncommuting horizontal fees of DawnCopy at the identity. The first pair uses no substitution error. -/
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

open Ember (Edge)
open Dawn.Slide (ModelAt fee)
open Flint (unit zeroMove)

def ChartModel (x y : UnitaryMatrix d) (δ r : ℝ) :=
  ∃ z, ModelAt 1 x y z (3/8*δ) (3/8*δ) 0 0 δ 0 (r*δ)

def fees (δ r : ℝ) (j k n : F) := 2*Dawn.Slide.fee (3/8*δ) (3/8*δ) 0 0 δ 0 (r*δ) n j k

theorem model {u v w : UnitaryMatrix d} {r : ℝ}
    (a : Near δ (u^19) 1) (b : Near δ (v^19) 1) (e : Crown.Pair (3/8*δ) u v)
    (f : Near (r*δ) x (ad w u)) (g : y = ad w v) :
    ChartModel x y δ r := by
  exact ⟨_,w,u,v,⟨zeroMove _,zeroMove _,zeroMove _,unit.mpr a,unit.mpr b,
    unit.mpr (Near.ck_one.mp e.first),unit.mpr (Near.ck_one.mp e.second)⟩,
    zeroMove _,unit.mpr f,g,rfl⟩

theorem exactModel {x y : UnitaryMatrix d} (a : Near δ (x^19) 1) (b : Near δ (y^19) 1)
    (e : Crown.Pair (3/8*δ) x y) : ChartModel x y δ 0 := by
  apply model (w:=1) a b e
  · rw [zero_mul,ad,one_mul,inv_one,mul_one]
    exact Near.refl _
  · simp only [ad,one_mul,inv_one,mul_one]

theorem arcBound {r : ℝ} (a : Near δ (x^19) 1) (p : ModelAt 1 x y z (3/8*δ) (3/8*δ) 0 0 δ 0 (r*δ)) :
    Edge (Dawn.head z y) x y (fees δ r) := by
  intro i j k n
  rw [fees,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact unit.mp (Dawn.Slide.both p (zeroMove x) (unit.mpr a) n i j k).1

theorem feeMean (δ r : ℝ) : all (fees δ r) ≤ 4*Dawn.Slide.charge (3/8*δ) (3/8*δ) 0 0 δ 0 (r*δ) := by
  have m (j k n : F) : fees δ r j k n^2 = 4*Dawn.Slide.fee (3/8*δ) (3/8*δ) 0 0 δ 0 (r*δ) n j k^2 := by
    unfold fees
    ring
  simp only [all,m,avg_mul]
  exact mul_le_mul_of_nonneg_left (Dawn.Slide.fullMean _ _ _ _ _ _ _) (by norm_num)

theorem main₀ (δ : ℝ) : all (fees δ 0) ≤ 41000*δ^2 := by
  apply (feeMean δ _).trans
  unfold Dawn.Slide.charge Dawn.Slide.mean Dawn.Slide.bend Dawn.Slide.step Dawn.Slide.toll Atlas.first Atlas.second
  linarith only [sq_nonneg δ]

theorem main₁ (δ : ℝ) : all (fees δ 1) ≤ 47000*δ^2 := by
  apply (feeMean δ _).trans
  unfold Dawn.Slide.charge Dawn.Slide.mean Dawn.Slide.bend Dawn.Slide.step Dawn.Slide.toll Atlas.first Atlas.second
  linarith only [sq_nonneg δ]

#print axioms arcBound
#print axioms main₁

end
end MIPStar.Connes.Phase3Obstruction.Sundial
