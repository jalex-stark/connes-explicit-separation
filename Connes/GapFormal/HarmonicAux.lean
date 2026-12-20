import Connes.GapFormal.HarmonicComplement

/-! costblock.tex eq:blockaux. First inequality, including the subtracted trace. -/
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


/-- Mass left after paying for the matching difference and both ends (eq:blockaux). -/
def spare (H E D : Op ι) := 2*delta H E D - ends H E D - sqF (matchOp H E D)
/-- Trace cost of the squared projector difference on both sides (eq:blockaux). -/
def squareCharge (H E D : Op ι) := tr (H*(E-D)^2*H*(E-D)^2)

include e in
omit [DecidableEq ι] in
/-- An outcome compression is supported by the projector on both sides (eq:blockaux). -/
lemma supports (U : Op ι) :
    E*(E*U*E) = E*U*E ∧ (E*U*E)*E = E*U*E := by
  constructor
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e.sq]
  · rw [Matrix.mul_assoc _ E E,e.sq]

include h e d

/-- Split the compressed difference into its matching block and ends (eq:blockaux). -/
lemma ends_match :
    sqF (E*H*E-D*H*D) = sqF (matchOp H E D) + ends H E D := by
  obtain ⟨i,j⟩ := supports e H
  obtain ⟨k,l⟩ := supports d H
  have r := rect_eq (self_nn h e.star) (self_nn h d.star) e d
    (i.trans j.symm) (k.trans l.symm)
  rw [j,l,← Matrix.mul_assoc _ E D,j,Matrix.mul_assoc E D _,k] at r
  simpa only [ends,Block.front,matchOp,Matrix.mul_assoc] using r

/-- Compute the mass minus the complementary pairing using the square trace cost (eq:blockaux). -/
lemma trace_compl :
    sqF H - dot H (keepOp E D*H*keepOp E D) =
      2*delta H E D - squareCharge H E D := by
  have s := h.posSemidef.isHermitian.eq
  rw [sq_trace h,dot,s,delta,square_mean s (by rw [conjTranspose_sub,e.star,d.star])]
  unfold keepOp squareCharge
  generalize (E-D)^2 = J
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,tr_sub,pow_two H]
  rw [rotate H (J*H),← Matrix.mul_assoc H H J,rotate (H*H)]
  simp only [Matrix.mul_assoc]
  ring

/-- The spare mass pays for the full square trace cost (eq:blockaux). -/
theorem aux : squareCharge H E D ≤ spare H E D := by
  have g := clip_bound e d H
  rw [ends_match h e d,trace_compl h e d] at g
  unfold spare
  linarith only [g]

#print axioms aux
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
