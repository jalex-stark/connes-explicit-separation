import Connes.Phase3Obstruction.CompassCost
import Deprecated.Connes.Phase3Obstruction.CompassTransfer

/-! Declarations formerly in `Connes.Phase3Obstruction.CompassCost` that no main theorem uses. -/

/-! Integrate the centered variances with the basic slide variance of AtlasAverage. -/
namespace MIPStar.Connes.Phase3Obstruction.Compass
open Atlas (Section Replica complement)
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

open Finset Hinge
open Oriented (arcSq)
variable {μ δ : ℝ}

open Atlas (toll)

theorem copyBounds (p : Replica D x y a b v h o μ δ) (dx : disp x D ≤ μ) (dy : disp y D ≤ μ) (n i j k : F) :
    WeightedNear D (xFee a b v h o μ δ n j k) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (yFee b v h o μ δ n k) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) ∧
    WeightedNear D (xFee a b v h o μ δ n j (k+n*j)) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (yFee b v h o μ δ n k) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have pos := (disp_pos _ _).trans dx
  have u := copyForward p dx dy n i j k
  have g := (copyForward p dx dy n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have f := (copyForward p dx dy n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at g
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at f
  unfold xFee yFee Atlas.toll
  exact ⟨u.1.mono (by linarith only [pos]),u.2.mono (by linarith only [pos]),
    g.mono (by linarith only [pos,disp_digit dx n]),
    f.mono (by linarith only [pos,disp_digit dy n])⟩

end
end MIPStar.Connes.Phase3Obstruction.Compass
