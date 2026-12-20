import Connes.GapFormal.HarmonicEndpoints

/-! costblock.tex eq:blockaux. The two ends and the matching rectangle. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

variable (P R : Projectors F ι)


include a b e d in
/-- Split a difference of compressed images into matching and discarded blocks (eq:blockaux). -/
lemma rect_eq (p : E*X = X*E) (q : D*Y = Y*D) :
    sqF (X*E-Y*D) = sqF (X*(E*D)-(E*D)*Y) +
      (sqF (X*E*(1-D)) + sqF (Y*D*(1-E))) := by
  have c : sqF (E*D*Y) = sqF (Y*D*E) := by
    rw [← adj,conjTranspose_mul,conjTranspose_mul,e.star,d.star,
      b.posSemidef.isHermitian.eq,Matrix.mul_assoc]
  rw [diff,diff,c,cross_dot a e d p q,dot,(Block.part_pos a e p).posSemidef.isHermitian.eq,
    ← Matrix.mul_assoc X E D]
  linarith only [split_r d (X*E),split_r e (Y*D)]

/-- Integrated cost of the matching block (eq:blockaux). -/
def same (E D : Op ι) :=
  Q.avg (fun u => sqF (image a Q u*(E*D)-(E*D)*image b Q u))

/-- Integrated distance between two images at the same label (eq:blockaux). -/
def pairCost (i : F) := Q.avg (fun u => sqF (slice Q h P i u-slice Q h R i u))

/-- The label distance is the matching cost plus the two end costs (eq:blockaux). -/
lemma pair_eq (p : Rule Q h P) (r : Rule Q h R) (i : F) :
    pairCost Q h P R i =
      same (pinch_pos P h) (pinch_pos R h) Q (P.E i) (R.E i) + ends H (P.E i) (R.E i) := by
  have w (u : ℝ) := rect_eq (sample_pos Q h P u) (sample_pos Q h R u) (orth P i)
    (orth R i) (sample_comm Q h P i u) (sample_comm Q h R i u)
  simp only [pairCost,slice_eq,w,Grid.add]
  simp only [← slice_eq,slice,norm_moment _ Q (p.piece i),norm_moment _ Q (r.piece i)]
  rfl

#print axioms rect_eq
#print axioms pair_eq
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
