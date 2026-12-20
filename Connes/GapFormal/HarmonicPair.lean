import Connes.GapFormal.HarmonicRectangle

/-! costblock.tex. Pair formula for D₁ and the separate variation estimate. -/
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

open Real
variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)


/-- Express twice the integrated label variance by two independent prompts (sec:flow). -/
lemma pair_stack :
    2*Q.avg (stackVar Q h p T) =
      p.E fun j => p.E fun l => ∑ i, pairCost Q h (T j) (T l) i := by
  unfold stackVar
  rw [← Grid.mul]
  simp only [Finset.mul_sum,← two_draws,Grid.sum,Grid.draw,Draw.sum,pairCost]

/-- Bound the distance at each label by its original change cost with the embedding factor
(sec:flow). -/
lemma pair_cap (P R : Projectors F ι) (k : Rule Q h P) (w : Rule Q h R)
    (l : Link (pinch_pos P h) (pinch_pos R h) Q) (i : F) :
    pairCost Q h P R i ≤ 4*delta H (P.E i) (R.E i) := by
  rw [pair_eq Q h P R k w]
  have g := lipschitz _ _ Q l (P.E i*R.E i)
  rw [← Matrix.mul_assoc,pinch_right,Matrix.mul_assoc (P.E i) (R.E i),pinch_left,
    ← Matrix.mul_assoc (P.E i) _ (R.E i),← Matrix.mul_assoc (P.E i)] at g
  unfold same
  have v := match_total h (orth P i) (orth R i)
  unfold matchOp at v
  have a : 0 ≤ ends H (P.E i) (R.E i) := add_nonneg (sqF_nn _) (sqF_nn _)
  linarith only [g,v,a]

/-- Control integrated conditional variation by twice the original change (sec:flow). -/
lemma scatter_cap (k : ∀ j, Rule Q h (T j))
    (r : ∀ j l, Link (pinch_pos (T j) h) (pinch_pos (T l) h) Q) :
    Q.avg (scatter Q h p T) ≤ 2*avgfull p T H := by
  refine (Grid.mono Q.toGrid (scatter_le Q h p T)).trans ?_
  have e := p.mono fun j => p.mono fun l =>
    sum_le_sum (s:=univ) fun i _ => pair_cap Q h (T j) (T l) (k j) (k l) (r j l) i
  rw [← pair_stack] at e
  simp only [← Finset.mul_sum,Draw.scale] at e
  unfold avgfull Block.full
  linarith only [e]

#print axioms pair_stack
#print axioms scatter_cap
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
