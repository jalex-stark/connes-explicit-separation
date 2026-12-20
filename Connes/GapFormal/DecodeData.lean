import Connes.GapFormal.DecodeLower

/-! costrank.tex. Concrete rank variables for n=18, d=14. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable (ρ : Reports F)


/-- Shared padded alphabet for field letters and polynomial reports (sec:directions). -/
abbrev Alphabet (F : Type) := F ⊕ Word F

/-- Evaluate a degree fourteen report at a specified parameter (sec:directions). -/
def readAt (t : F) : Word F → F := evalAt (n:=14) t

/-- Two distinct reports agree only up to the degree cutoff (sec:directions). -/
lemma small_collision (q : Fintype.card F = 2^18) :
    HS.Collision (Par) readAt Grove.h := by
  have k := Wire.collision (F:=F) 14
  rw [q,show ((↑(2^18:ℕ)):ℝ) = 262144 by norm_num] at k
  exact k

/-- Choose a most likely scalar value at each point (sec:directions). -/
def mode (x : Point F) := champion (pointLaw ρ x).w
/-- Sorted padded point distribution (sec:directions). -/
def U (x : Point F) := down (left (Word F) (pointLaw ρ x).w)
/-- Line report rank vector after evaluation at a parameter (sec:directions). -/
def P (w : Line F) := profile readAt (ρ w)
/-- Mean of the evaluated report rank vectors (sec:directions). -/
def Z := overall (P ρ)
/-- Mean collision excess of observations on one line (sec:directions). -/
def D (w : Line F) := delta (Par) readAt (ρ w)
/-- Mean rank vector of one line (sec:directions). -/
def R (w : Line F) := groupMean (P ρ) w
/-- Leading rank gap of one line (sec:directions). -/
def bs (w : Line F) := spread (R ρ w)
/-- Remaining mass of one line (sec:directions). -/
def ls (w : Line F) := rest (R ρ w)
/-- Centered hit statistic for the point modes along a line (sec:directions). -/
def ws (w : Line F) := signedHit (Par) readAt (mode ρ ∘ run w) (ρ w)
/-- Centered agreement of the closest report to the modes along a line (sec:directions). -/
def ss (w : Line F) := affinity (Par) readAt (mode ρ ∘ run w)

/-- Each line rank vector is a decreasing probability vector (sec:directions). -/
lemma r_shape (w : Line F) : Shape (R ρ w) := row_shape (Par) readAt (ρ w)

/-- The overall rank mean is a decreasing probability vector (sec:directions). -/
lemma z_shape : Shape (Z ρ) := shape_mean (Lns) (r_shape ρ)

/-- Mean collision excess on a line is nonnegative (sec:directions). -/
lemma d_pos (w : Line F) : 0 ≤ D ρ w :=
  (Par).nn fun t => excess_pos (ρ w) (readAt t)

#print axioms small_collision
#print axioms z_shape
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
