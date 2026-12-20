import Connes.GapFormal.BlockYoung
import Connes.GapFormal.BlockSeparate

/-! costramp.tex eq:rampdist, matching blocks. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Bill
variable {Q : Grid}

/-- Moore-Penrose inverse of a positive matrix by spectral evaluation (eq:rampdist). -/
def pinv := act a fun i => (eig a i)⁻¹

/-- Trace weight using the generalized inverse of the first operator (eq:rampdist). -/
def fee (Z : Op ι) (T : Op ι) := tr (Tᴴ * pinv a * T * Z)

variable (T L R : Op ι)

/-- Rewrite the reversed trace weight by cyclicity (eq:rampdist). -/
lemma fee_rev : fee b X Rᴴ = tr (Rᴴ * X * R * pinv b) := by
  rw [fee,conjTranspose_conjTranspose,Matrix.mul_assoc (R * pinv b),
    rotate (R * pinv b),← Matrix.mul_assoc]

/-- Integrate the matching estimate with both inverse weights (eq:rampdist). -/
lemma joint_bound (k : Paired a b Q) (e : X*T-T*Y = R-L) :
    Q.normInt (fun u => sqF (J a u*T-T*J b u)) ≤
      sqF (X*T-T*Y)/2 + (fee a Y L + fee b X Rᴴ) := by
  rw [integrated a b T k,← resolve a b (X*T-T*Y),fee_rev]
  have f := weighted a b L (fun i => (eig a i)⁻¹) (eig b)
  have g := weighted a b R (eig a) (fun i => (eig b i)⁻¹)
  rw [act_eig] at f g
  unfold fee pinv
  rw [← f,← g]
  simp only [Finset.sum_div,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have d := tile_comm a b T i j
  rw [e,tile_sub] at d
  rw [e,tile_sub]
  exact balanced_weights (eig_nonneg a i) (eig_nonneg b j) _ _ _ d

/-- Fraction assigned to the squared intertwining error (eq:rampdist). -/
def blend : ℝ := 74/143

/-- Interpolate the matching estimate with the unweighted contraction (eq:rampdist). -/
theorem matching (k : Paired a b Q) (e : X*T-T*Y = R-L) :
    Q.normInt (fun u => sqF (J a u*T-T*J b u)) ≤
      blend*sqF (X*T-T*Y) + 2*(1-blend)*(fee a Y L + fee b X Rᴴ) := by
  unfold blend
  linarith only [joint_bound a b T L R k e,contraction a b T k]

#print axioms matching
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
