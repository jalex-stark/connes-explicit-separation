import Connes.GapFormal.TileTranslate

/-! costfree.tex. Eq:fourier as a genuine array of projections. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

open BridgeWalsh (ip ip_self ip_sym ip_sum_r ip_smul_l ip_smul_r)
open BridgeHybrid (group part)
local notation "N₂" => BridgeJoin.sq
variable (L : A → V × V) (R : B → V × V)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

variable (P : Pairing F V) [DecidableEq V]
omit [Fintype F]

/-- First row projectors grouped by the seed value (sec:freegame). -/
def seedL := group S.row1 (fun a => (L a).1)
/-- First column projectors grouped by the seed value (sec:freegame). -/
def seedR := group S.col1 (fun b => (R b).1)
/-- Joint vector after a left seed projection (sec:freegame). -/
def basisL (j : V) := ((seedL L S).E j ⊗ₖ (1 : Op κ)) *ᵥ v
/-- Joint vector after a right seed projection (sec:freegame). -/
def basisR (j : V) := ((1 : Op ι) ⊗ₖ (seedR R S).E j) *ᵥ v

/-- Signed observable from the second row (sec:freegame). -/
def X (k : V) := phaseOp P S.row2 (fun a => (L a).2) k
/-- Signed observable from the second column (sec:freegame). -/
def Y (k : V) := phaseOp P S.col2 (fun b => (R b).2) k

/-- Difference between the left branch and the translated signed right branch (sec:freegame). -/
def difference (k j : V) :=
  basisL L S v j - (X L S P k ⊗ₖ Y R S P k) *ᵥ basisR R S v (j+k)

/-- Compute the Walsh transform of the translated difference (sec:freegame). -/
lemma transformed (k x : V) : walsh P (difference L R S v P k) x =
    (phaseOp P S.row1 (fun a => (L a).1) x ⊗ₖ (1 : Op κ)) *ᵥ v -
    (X L S P k ⊗ₖ Y R S P k) *ᵥ
      (sgn (P.twist.bit x k) •
        (((1 : Op ι) ⊗ₖ phaseOp P S.col1 (fun b => (R b).1) x) *ᵥ v)) := by
  unfold difference
  rw [walsh_sub,applied,translation P k x (basisR R S v),on_left,on_right]
  rfl

/-- Identify the endpoint cost with a transformed squared norm (sec:freegame). -/
lemma array (k x : V) :
    cost P S v (grid P L R) x k = N₂ (walsh P (difference L R S v P k) x) := by
  have h := kron_unit (show (1 : Op ι)ᴴ * 1 = 1 by simp)
    (obs_unit S.col2 (fun b => P.twist.bit (R b).2 k))
  rw [cost,Board.endpoint,← chord_unit h,chord_sq,transformed]
  simp only [Board.start,Board.finish,Grid.cube,Grid.mask,grid,code,BridgePath.joint,
    X,Y,phaseOp,← Matrix.smul_mulVec,← kronecker_smul,mulVec_mulVec,
    ← mul_kronecker_mul,obs_square,Matrix.one_mul,Matrix.mul_one]

#print axioms transformed
#print axioms array
end MIPStar.GapFormal.ScalePrice.Tile
