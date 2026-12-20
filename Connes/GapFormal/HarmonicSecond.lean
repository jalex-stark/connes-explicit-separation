import Connes.GapFormal.HarmonicBoth

/-! costblock.tex. The second bound on R₁. -/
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


/-- Average the spare mass over two independent prompts and all labels (sec:flow). -/
def reserve (H : Op ι) := p.E fun j => p.E fun l =>
  ∑ i, spare H ((T j).E i) ((T l).E i)

/-- Mean squared mass in the doubly missed corners (sec:flow). -/
def corners (u : ℝ) := p.E fun j => p.E fun l =>
  ∑ i, sqF ((1-(T j).E i)*slice Q h (T l) i u*(1-(T j).E i))

/-- Bound twice the missed cost by the label variance and corner terms (sec:flow). -/
lemma both_at (u : ℝ) : 2*side Q h p T u ≤ stackVar Q h p T u + corners Q h p T u := by
  have v := p.mono fun j =>
    sum_le_sum (s:=univ) fun i _ => shifted_at Q h p T j i u
  rw [side,miss_eq p T _ (fun i => (kept_nn Q h p T u i).posSemidef.isHermitian.eq)]
  simp only [Draw.sum,Draw.scale,sum_add_distrib,← Finset.mul_sum,Draw.add] at v
  simp only [Draw.sum,stackVar,corners,← Block.centered]
  exact v

/-- Use spare mass to pay for the integrated corner terms (sec:flow). -/
theorem side_second (k : ∀ j, Rule Q h (T j)) :
    2*Q.avg (side Q h p T) ≤ Q.avg (stackVar Q h p T) + reserve p T H := by
  have v := Grid.mono Q.toGrid (both_at Q h p T)
  rw [Grid.mul,Grid.add] at v
  refine v.trans (add_le_add le_rfl ?_)
  unfold corners reserve
  simp only [Grid.draw,Grid.sum]
  exact p.mono fun j => p.mono fun l => sum_le_sum fun i _ =>
    corner_cost Q h (T j) (T l) (k l) i

#print axioms side_second
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
