import Connes.GapFormal.BlockCompression
import Connes.GapFormal.BlockPair

/-! costramp.tex eq:rampdist. Scalar square moment of a lost end. -/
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

/-- The cutoff of a pinching commutes with each outcome projector (eq:rampdist). -/
lemma cut_comm (p : E*X = X*E) (u : ℝ) : E*J a u = J a u*E :=
  fc_reduce a p (fun x => cut x u)

/-- Express a left product norm as a trace against the square (eq:rampdist). -/
lemma hs_right (T : Op ι) (p : Xᴴ = X) : sqF (X*T) = tr (T*Tᴴ*X^2) := by
  rw [sqF,dot,conjTranspose_mul,p,← Matrix.mul_assoc,rotate _ T,pow_two]
  simp only [Matrix.mul_assoc]

/-- Integrate the squared norm of the cutoff acting on a block (eq:rampdist). -/
lemma cut_moment (k : Fits Q (eig a)) (T : Op ι) :
    Q.normInt (fun u => sqF (J a u*T)) = sqF (X*T)/t := by
  simp_rw [hs_right T (cut_nn a _).posSemidef.isHermitian.eq]
  rw [Grid.normInt,trace_pair a k,hs_right T a.posSemidef.isHermitian.eq]
  unfold scale t
  ring

/-- Evaluate the normalized square moment of a discarded end (eq:rampdist). -/
lemma front_moment (p : X*E = E*H*E) (k : Fits Q (eig a)) (D : Op ι) :
    Q.normInt (fun u => sqF (J a u*E*(1-D))) = sqF (front H E D)/t := by
  simp_rw [Matrix.mul_assoc (J a _) E]
  rw [cut_moment a k,← Matrix.mul_assoc,p,front]

include e d in
/-- Bound the integrated row cost by matching cost and both end moments (eq:rampdist). -/
lemma row_norm (l : E*X = E*H*E) (m : X*E = E*H*E)
    (z : D*Y = D*H*D) (w : Y*D = D*H*D) (k : Paired a b Q) :
    Q.normInt (fun u => row (J a u) (J b u) E D) ≤
    Q.normInt (fun u => sqF (J a u*(E*D)-(E*D)*J b u)) + ends H E D/t := by
  refine (Q.norm_mono fun u => row_bound (cut_nn a u) (cut_nn b u) e d
    (cut_comm a (l.trans m.symm) u) (cut_comm b (z.trans w.symm) u)).trans_eq ?_
  rw [Grid.norm_add,Grid.norm_add,front_moment a m k.lhs,front_moment b w k.rhs,
    ends,add_div]

#print axioms cut_moment
#print axioms row_norm
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
