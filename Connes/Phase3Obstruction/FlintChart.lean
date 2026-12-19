import Connes.Phase3Obstruction.CompassMoments

/-! Apply the centered slide of Compass to the uniform chart of
OrientedWalk. The weight is the identity so all displacements vanish. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open FiveSharp Crown Crown.Grid ConnesSeven AltPort Residue Finset Weighted
open Oriented (Chart all)
open Compass (xFee yFee roll axis slope advance)
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}

def leftFee (j k n : F) := 2*xFee 1 1 0 0 1 0 (2/7) n j k
def rightFee (k n : F) := 2*yFee 1 0 0 1 0 (2/7) n k

theorem unit : WeightedNear 1 δ x y ↔ Near δ x y := by
  unfold WeightedNear
  rw [mul_one]
  rfl

theorem zeroMove (a : UnitaryMatrix d) : disp a 1 ≤ 0 := by
  rw [disp,act,matrixUnitaryConjugation_one,sub_self,hsNorm_zero]

theorem chart (p : Clean δ a b) (h : Pair δ a b) (u : Near (2*δ) x a) (v : Near (2*δ) y b) :
    Chart a b x y δ leftFee rightFee := by
  have g : Atlas.Section 1 a b δ δ 0 0 δ :=
    ⟨zeroMove _,zeroMove _,zeroMove _,unit.mpr p.ox,unit.mpr p.oy,
      unit.mpr (Near.ck_one.mp h.first),unit.mpr (Near.ck_one.mp h.second)⟩
  intro i j k n
  obtain ⟨l,r⟩ := Compass.forward g n i j k
  have w := mul_le_mul_of_nonneg_right (val_bound n) p.ox.pos
  constructor
  · apply (((u.pow n.val).left _).trans (unit.mp l)).mono
    unfold leftFee xFee roll Compass.slide Atlas.toll Compass.delta Compass.bank
      Compass.slope Compass.step Compass.bend
    linarith only [w]
  · apply (((v.pow n.val).left _).trans (unit.mp r)).mono
    unfold rightFee yFee axis Atlas.toll
    linarith only [w]

#print axioms chart
end
end MIPStar.Connes.Phase3Obstruction.Flint
