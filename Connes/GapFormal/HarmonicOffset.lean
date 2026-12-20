import Connes.GapFormal.HarmonicCredit

/-! costweighted.tex eq:deduct. The Bessel contributions and their shared cross term. -/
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


include e d

/-- The weighted missed blocks have the same cross term as the leakage blocks (eq:deduct). -/
lemma wing_dot : dot (wing h D E) (wing h E D)ᴴ = dot (leak H D E)ᴴ (leak H E D) := by
  rw [dot_sym,wing_star h e d,wing,sand_any,conjTranspose_mul,
    (orth_complement e).star,d.star,dot,conjTranspose_conjTranspose]
  unfold Block.leak
  rw [Matrix.mul_assoc (H*_) H _,rotate (H*((1-E)*D))]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ E E,e.sq]
  have k := compress_tr D (H*(1-D)*E*H*(1-E)) d
  simp only [← Matrix.mul_assoc] at k
  rw [k]

include h l m z w in
/-- The trace offset covers the inverse costs and their signed interaction (eq:deduct). -/
theorem offset_lb : burden a b H E D + interaction H E D ≤ offset H E D := by
  have u := wing_fee a b h e d l m z
  have v := wing_fee b a h d e z w l
  rw [offset,← sand_sq h (by rw [conjTranspose_sub,e.star,d.star]),
    ← wing_sum h e d,diff,adj,wing_dot h e d,burden,interaction]
  linarith only [u,v]

include h in
/-- The trace offset is nonnegative (eq:deduct). -/
lemma offset_nn : 0 ≤ offset H E D := by
  rw [offset,← sand_sq h (by rw [conjTranspose_sub,e.star,d.star])]
  exact sqF_nn _

#print axioms wing_dot
#print axioms offset_lb
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
