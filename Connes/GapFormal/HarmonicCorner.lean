import Connes.GapFormal.HarmonicAux

/-! costblock.tex eq:blockaux. Moment of the double compression. -/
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


include h e d in
/-- Bound a double compression onto the missed outcome by the trace cost (eq:blockaux). -/
lemma corner :
    sqF ((1-D)*(E*H*E)*(1-D)) ≤ squareCharge H E D := by
  have a := self_nn (ortho_pos (orth_complement d)) e.star
  have w : E*(1-D)*E ≤ (E-D)^2 := by
    rw [split_square e d]
    exact le_add_of_nonneg_right (self_nn (ortho_pos d) (orth_complement e).star)
  rw [norm_compress (orth_complement d) (self_nn h e.star).posSemidef.isHermitian.eq,
    (orth_complement d).star,squareCharge]
  refine le_trans (le_of_eq ?_) ((retained a w h.posSemidef.isHermitian.eq).trans_eq ?_)
  · simp only [← Matrix.mul_assoc]
    rw [rotate _ E]
    simp only [Matrix.mul_assoc]
  · rw [rotate _ H]
    simp only [Matrix.mul_assoc]

/-- The trace cost is invariant under exchanging the two projectors (eq:blockaux). -/
lemma square_flip (H E D : Op ι) : squareCharge H E D = squareCharge H D E := by
  unfold squareCharge
  simp only [← neg_sub E D,pow_two,neg_mul_neg]

/-- Charge the integrated missed corner to the trace cost at the original label (eq:blockaux). -/
lemma corner_cost (k : Rule Q h R) (i : F) :
    Q.avg (fun u => sqF ((1-P.E i)*slice Q h R i u*(1-P.E i))) ≤
      spare H (P.E i) (R.E i) := by
  refine (compress_bound _ Q (k.piece i) (orth_complement (orth P i))).trans ?_
  exact (corner h (orth R i) (orth P i)).trans
    ((square_flip H _ _).le.trans (aux h (orth P i) (orth R i)))

#print axioms corner_cost
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
