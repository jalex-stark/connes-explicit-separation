import Connes.GapFormal.MarchCharge

/-! costshift.tex. Separate one disagreeing block, using the full X stack. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

/-- Group of outcomes matching the reference in one restricted test (sec:freegame). -/
def cell (i : Fin 3) := coarse J (K.test i) (K.test i z)
/-- Displacement of the matching group from the midpoint (sec:freegame). -/
def leftOver (i : Fin 3) := (cell K J z i - center J z) *ᵥ v

/-- Difference of the observed and reference signs (sec:freegame). -/
def delta (k u : V) := sign K z.1 u k - sign K z.1 z.2 k

/-- The selected block in the correct question component of the X stack (sec:freegame). -/
def piece (k u : V) := delta K z k u •
  (X.E u *ᵥ cell K J z (pick K z u) *ᵥ v)

/-- Error remaining after removing the selected block (sec:freegame). -/
def residue (k u : V) := X.E u *ᵥ cost K J X v z.1 k - piece K J X v z k u

omit [Fintype ι] [DecidableEq ι] in
/-- Insert the common midpoint into the scalar-vector difference (sec:freegame). -/
lemma rearrange (a b : ℝ) (w x y t : ι → ℂ) :
    a • w - x - (a-b) • t =
    a • (w-y) - (x-b • y) - (a-b) • (t-y) := by
  simp only [sub_smul,smul_sub]
  abel

/-- Decompose the residual error into the midpoint deviations (sec:freegame). -/
lemma rearranged (k u : V) :
    residue K J X v z k u =
    sign K z.1 u k • (X.E u *ᵥ (branch J z.1 - center J z) *ᵥ v) -
    X.E u *ᵥ deviation K J v z k -
    delta K z k u • (X.E u *ᵥ leftOver K J v z (pick K z u)) := by
  unfold residue cost piece delta deviation leftOver
  rw [mulVec_sub,mulVec_mulVec _ _ (walk K X z.1 k)]
  simp only [walk,proj_obs,smul_mulVec,sign,Matrix.sub_mulVec,mulVec_sub,mulVec_smul]
  exact rearrange _ _ _ _ _ _

/-- Bound the squared residual by the separate squared deviations (sec:freegame). -/
lemma residue_bound (k u : V) :
    N₂ (residue K J X v z k u) ≤
    4*N₂ (X.E u *ᵥ (branch J z.1 - center J z) *ᵥ v) +
    4*N₂ (X.E u *ᵥ deviation K J v z k) +
    2*((delta K z k u)^2 * N₂ (X.E u *ᵥ leftOver K J v z (pick K z u))) := by
  rw [rearranged]
  refine (triple _ _ _).trans ?_
  rw [sq_scale,sq_scale,sign_sq,one_mul]

#print axioms rearranged
#print axioms residue_bound
end MIPStar.GapFormal.ScalePrice.Travel
