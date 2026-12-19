import Connes.Phase3Obstruction.NorthPair

/-! Keep the two endpoint digit costs in the power comparison. -/
namespace MIPStar.Connes.Phase3Obstruction.North
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
open Atlas (Section Replica)
open Model (conjugateMul)
open Compass (roll axis)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {a b v h o μ δ : ℝ}

open Compass (center)

def toll (v o μ δ : ℝ) := 6*o+36*v+54*δ+582*μ

def change (b v h o μ δ : ℝ) (n j k : F) :=
  Compass.delta b v h o n j k + fee μ δ * (center k+center (k-n*j))

def xFee (a b v h o μ δ : ℝ) (n j k : F) :=
  roll a b v h o j*arc n+toll v o μ δ+change b v h o μ δ n j k+a*Compass.advance n j k

def yFee (b v h o μ δ : ℝ) (n k : F) :=
  axis b v h o*arc n+toll v o μ δ+(b*arc n+2*fee μ δ)*center k

theorem copyBounds (p : Replica D x y a b v h o μ δ) (dx : disp x D ≤ μ) (dy : disp y D ≤ μ) (ox : WeightedNear D o (x^19) 1) (n i j k : F) :
    WeightedNear D (xFee a b v h o μ δ n j k) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (yFee b v h o μ δ n k) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) ∧
    WeightedNear D (xFee a b v h o μ δ n j (k+n*j)) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (yFee b v h o μ δ n k) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have pos := (disp_pos _ _).trans dx
  have g := (left p dx dy ox n (i-n) j (k+n*j)).symm.right (x^n.val)⁻¹
  have f := (right p dx dy n i (j-n) k).symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at g
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at f
  have u := left p dx dy ox n i j k
  have v := right p dx dy n i j k
  unfold xFee yFee change toll center
  unfold center at f v
  unfold fee at g f u v ⊢
  rw [add_sub_cancel_right]
  exact ⟨u.mono (by linarith only [pos]),v.mono (by linarith only [pos]),
    g.mono (by linarith only [disp_digit dx n]),
    f.mono (by linarith only [disp_digit dy n])⟩

#print axioms copyBounds
end
end MIPStar.Connes.Phase3Obstruction.North
