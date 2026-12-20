import Connes.Phase3Obstruction.EmberMain

/-! With the central coordinate erased, directly apply the short representatives in DawnFlat. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open Crown Crown.Grid AltPort FiveSharp Weighted Accel ConnesSeven Residue Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Dawn (Prefix word chart lineY angle factor flatPrefix)
open Oriented (pairMeanEq pairPrice all)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
variable {d : ℕ} {c : Prefix d} {x y z : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {p : F → F → F → ℝ}

open Dawn.Slide (flatStep flatBase flatValue flatMean flatExact)
open Flint (unit zeroMove)

def feesPlain (δ : ℝ) (j _ n : F) := 2*(flatStep (3/2*δ) 0 j*arc n+flatBase 0 δ)

theorem linePlain (a : Near δ (x^19) 1) (b : Near δ (y^19) 1) (f : Near (3/2*δ) (ck x y) 1) :
    Edge (flatPrefix x) x y (feesPlain δ) := by
  intro i j k n
  rw [feesPlain,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact unit.mp (Dawn.Slide.flatBoth (zeroMove x) (zeroMove y)
    (unit.mpr a) (unit.mpr b) (unit.mpr f) n i j).1

theorem costPlain (δ : ℝ) : all (feesPlain δ) ≤ 9500*δ^2 := by
  have e (j k : F) : avg (fun n => feesPlain δ j k n ^ 2) = 4*flatValue (3/2*δ) 0 δ j := by
    simp only [feesPlain,mul_pow,avg_mul]
    rw [Oriented.arcSq]
    unfold flatValue
    ring
  simp only [all,e,avg_const,avg_mul,flatExact]
  unfold flatMean flatBase
  linarith only [sq_nonneg δ]

#print axioms linePlain
#print axioms costPlain

end
end MIPStar.Connes.Phase3Obstruction.Ember
