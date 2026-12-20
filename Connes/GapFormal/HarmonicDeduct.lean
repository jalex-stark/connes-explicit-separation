import Connes.GapFormal.HarmonicWeighted

/-! costweighted.tex eq:deduct with the exact rational weights, per matched label. -/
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


/-- Combine the two signed estimates at the selected rational coefficients (eq:deduct). -/
lemma deduction {A M D F W B L U : ℝ} (p : 0 ≤ A) (q : 0 ≤ L) (v : 0 ≤ D)
    (c : L = 2*D-A-M) (t : W+B ≤ U)
    (r : 2*(251/1000)*W ≤ (251/1000)^2*A + L)
    (s : 2*(251/1000)*W ≤ (251/1000)^2*A + L + 2*B)
    (g : F ≤ rateK*M + rateG*W + rateJ*B) :
    827/1000*(F+A) + 346/1000*A + 654/1000*L ≤ 2417/1000*D + (1/3)*U := by
  unfold rateJ rateG rateK at g
  linarith only [p,q,v,c,t,r,s,g]

include h e d l m z w in
/-- Obtain the joint deduction for a single matched label (eq:deduct). -/
theorem deducted (k : Link a b Q) :
    827/1000*(same a b Q E D+ends H E D) + 346/1000*ends H E D +
      654/1000*spare H E D ≤ 2417/1000*delta H E D + (1/3)*offset H E D := by
  have g := alternatives a b h e d l m z w (r:=251/1000) (by norm_num)
  exact deduction (add_nonneg (sqF_nn _) (sqF_nn _)) (spare_nn h e d) (sqF_nn _) rfl
    (offset_lb a b h e d l m z w) g.1 g.2 (same_bound a b Q h e d l m z k)

#print axioms deduction
#print axioms deducted
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
