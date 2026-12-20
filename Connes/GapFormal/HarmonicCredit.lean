import Connes.GapFormal.HarmonicTerms

/-! costweighted.tex eq:deduct. Two components of the common energy. -/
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

variable (l : E*X = E*H*E) (m : X*E = E*H*E)
  (z : D*Y = D*H*D) (w : Y*D = D*H*D)


/-- Weight a one-sided missed block by the input square root on both sides (eq:deduct). -/
def wing (E D : Op ι) := sandwich h ((1-E)*D)

/-- Evaluate a pairing of two square root sandwiches (eq:deduct). -/
lemma sand_any (U V : Op ι) :
    dot (sandwich h U) (sandwich h V) = tr (H*Uᴴ*H*V) := by
  rw [dot,sandwich,sandwich,conjTranspose_mul,conjTranspose_mul,root_star]
  calc
    _ = tr (root h*(Uᴴ*H*V)*root h) := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc (root h) (root h),root_sq]
    _ = _ := by rw [cycle,root_sq]; simp only [Matrix.mul_assoc]

include e d

/-- Compute the adjoint of a weighted missed block (eq:deduct). -/
lemma wing_star : (wing h E D)ᴴ = sandwich h (D*(1-E)) := by
  simp only [wing,sandwich,conjTranspose_mul,root_star,d.star,
    (orth_complement e).star,Matrix.mul_assoc]

/-- Recover the weighted projector difference from the two missed blocks (eq:deduct). -/
lemma wing_sum : wing h D E - (wing h E D)ᴴ = sandwich h (E-D) := by
  rw [wing_star h e d,wing,sandwich,sandwich,sandwich,← Matrix.sub_mul,← Matrix.mul_sub]
  rw [Matrix.sub_mul,Matrix.mul_sub D,Matrix.one_mul,Matrix.mul_one]
  rw [sub_sub_sub_cancel_right]

include l m b z in
/-- Each inverse trace weight is bounded by a squared missed block norm (eq:deduct). -/
lemma wing_fee : Block.fee a Y (leak H E D) ≤ sqF (wing h E D) := by
  refine (bound_left (block_schur a h e l (l.trans m.symm) ((1-E)*D)) b).trans_eq ?_
  rw [wing,sqF,sand_any]
  have s : (1-E)*D*Y = (1-E)*D*H*D := by
    rw [Matrix.mul_assoc,z]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ ((1-E)*D) Y,s,conjTranspose_mul,d.star,(orth_complement e).star]
  simp only [Matrix.mul_assoc]
  rw [rotate D]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ D D,d.sq,rotate _ D,← Matrix.mul_assoc D _ H,rotate _ H]
  simp only [Matrix.mul_assoc]

#print axioms wing_fee
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
