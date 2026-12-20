import Connes.GapFormal.BlockBessel

/-! costramp.tex eq:rampdist. Both same-label estimates with the
two discarded ends of the rectangular decomposition. -/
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

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

/-- Sum of the two discarded end costs for one label (eq:rampdist). -/
def ends (H E D : Op ι) := sqF (front H E D) + sqF (front H D E)

include h e d in
/-- Bound the matching difference and both ends by twice the change cost (eq:rampdist). -/
lemma match_total : sqF (matchOp H E D) + ends H E D ≤ 2*delta H E D := by
  have r := split_delta d e H
  rw [delta_sym H D] at r
  unfold ends
  linarith only [r,split_delta e d H,match_bound e d h.posSemidef.isHermitian.eq,
    sqF_nn (rest H E D),sqF_nn (rest H D E)]

include h e d in
/-- Charge the integrated matching error and both ends to the blended cost (eq:rampdist). -/
lemma match_charge (l : E*X = E*H*E) (m : X*E = E*H*E)
    (z : D*Y = D*H*D) (w : Y*D = D*H*D) (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u*(E*D)-(E*D)*J b u)) + ends H E D/t ≤
      2*blend*delta H E D := by
  have r : X*(E*D)-(E*D)*Y = matchOp H E D := by
    rw [← Matrix.mul_assoc,m,Matrix.mul_assoc E D Y,z,matchOp]
    simp only [Matrix.mul_assoc]
  have c := matching a b (E*D) (leak H E D) (leak H D E)ᴴ k
    (r.trans (match_difference e d h.posSemidef.isHermitian.eq))
  rw [r,conjTranspose_conjTranspose] at c
  have f := bessel a b h e d l m w
  have g := bessel b a h d e z w m
  have j := split_delta d e H
  rw [delta_sym H D] at j
  unfold ends
  simp only [blend,t] at f g c ⊢
  linarith only [j,split_delta e d H,match_bound e d h.posSemidef.isHermitian.eq,f,g,c]

include h e d in
/-- Keep a deduction for discarded ends in the contraction estimate (eq:rampdist). -/
lemma match_lip (m : X*E = E*H*E) (z : D*Y = D*H*D) (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u*(E*D)-(E*D)*J b u)) + ends H E D/t ≤
      2*delta H E D - (1-1/t)*ends H E D := by
  have l := contraction a b (E*D) k
  have r : X*(E*D)-(E*D)*Y = matchOp H E D := by
    rw [← Matrix.mul_assoc,m,Matrix.mul_assoc E D Y,z,matchOp]
    simp only [Matrix.mul_assoc]
  rw [r] at l
  unfold t
  linarith only [l,match_total h e d]

#print axioms match_charge
#print axioms match_lip
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
