import Connes.GapFormal.BlockTiles
import Connes.GapFormal.RampNorm

/-! costramp.tex eq:rampdist. Common rule for two pinched matrices. -/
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

/-- All weights used in a spectral comparison are on the same grid (eq:rampdist). -/
structure Paired (Q : Grid) : Prop where
  lhs : Fits Q (eig a)
  rhs : Fits Q (eig b)
  cross : ∀ i j, Q.avg (fun u => cut (eig a i) u * cut (eig b j) u) =
    mixed (root (eig a i)) (root (eig b j))

/-- A shared spectral rule gives the required paired moments (eq:rampdist). -/
lemma paired {I : Type} {s : I → ℝ} (m : Fits Q s)
    (f g : ι → I) (l : ∀ i, s (f i) = eig a i) (r : ∀ j, s (g j) = eig b j) :
    Paired a b Q := by
  refine ⟨?_,?_,?_⟩
  · simpa only [l] using m.sub f
  · simpa only [r] using m.sub g
  · intro i j
    simpa only [l,r] using m.joint (f i) (g j)

/-- Normalized squared ramp distance between two eigenvalues (eq:rampdist). -/
def distance (x y : ℝ) := metric (root x) (root y)

/-- Compute the integrated scalar distance using the paired moments (eq:rampdist). -/
lemma scalar (k : Paired a b Q) (i j : ι) :
    Q.normInt (fun u => (cut (eig a i) u-cut (eig b j) u)^2) =
      distance (eig a i) (eig b j) := by
  unfold Grid.normInt distance metric
  have e (x y : ℝ) : (x-y)^2 = x*x+y*y-2*(x*y) := by ring
  simp_rw [e,Grid.sub,Grid.add,Grid.mul,k.lhs.joint,k.rhs.joint,k.cross]

/-- The ramp distance is bounded by the squared eigenvalue difference (eq:rampdist). -/
lemma lip {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : distance x y ≤ (x-y)^2 := by
  simpa only [fifth p,fifth q] using (bounds (root_pos p) (root_pos q)).1

/-- Control the distance with the balanced weight from both eigenvalues (eq:rampdist). -/
lemma balanced {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) :
    2*(x^2+y^2)*distance x y ≤ (x^2-y^2)^2 := by
  simpa only [tenth p,tenth q] using (bounds (root_pos p) (root_pos q)).2

/-- Bound distance using the two separate squared eigenvalues (eq:rampdist). -/
lemma separate {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : distance x y ≤ (x^2+y^2)/t := by
  simpa only [tenth p,tenth q] using Ramp.simple (root_pos p) (root_pos q)

#print axioms scalar
#print axioms balanced
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
