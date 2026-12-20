import Connes.GapFormal.Sampler

/-! Dinur/paper/costprices.tex test B, costreuse.tex. Two independent
full continuations, with roles reversed at the two addresses. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler
variable (a : Sampler d X R)

/-- Two continuations leave the selected anchor law unchanged (sec:prices). -/
lemma two_addr (f : T → ℝ) :
    a.two.E (fun z => f z.1) = d.sample.E f := by
  simp only [two,Draw.product_E,Draw.const]

/-- The reversed anchor also retains the original law (sec:prices). -/
lemma two_back (f : T → ℝ) :
    a.two.E (fun z => f (d.back z.1)) = d.sample.E f :=
  (a.two_addr (fun z => f (d.back z))).trans (d.symm f)

/-- The first continuation has the single-tape law (sec:prices). -/
lemma two_first (f : T → R → ℝ) :
    a.two.E (fun z => f z.1 z.2.1) = a.tape.E (fun z => f z.1 z.2) := by
  simp only [two,tape,Draw.product_E,Draw.const]

/-- The second continuation has the single-tape law at the reversed anchor (sec:prices). -/
lemma two_second (f : T → R → ℝ) :
    a.two.E (fun z => f (d.back z.1) z.2.2) = a.tape.E (fun z => f z.1 z.2) := by
  simp only [two,tape,Draw.product_E,Draw.const]
  exact d.symm (fun z => a.data.E (f z))

/-- Exchanging the two full prompts preserves the cross law (sec:prices). -/
lemma cross_swap (f : X × X → ℝ) :
    a.cross.E (fun z => f z.swap) = a.cross.E f := by
  simp only [cross,crossPair,two,Draw.product_E,Draw.map_E]
  conv_rhs =>
    rw [← d.symm]
    simp only [d.twice]
  refine d.sample.cong fun z => ?_
  exact a.data.flip a.data (fun x y => f (a.full z x,a.full (d.back z) y))

/-- Fair orientation of the cross test agrees with its two-continuation construction
(sec:prices). -/
theorem same_cross (f : X × X → ℝ) :
    (fair a.menu.B).E f = a.two.E (fun z => f (a.crossPair z)) := by
  change (fair a.cross).E f = _
  rw [fair_E,a.cross_swap,add_self_div_two,cross,Draw.map_E]

/-- The first cross prompt has the ordinary full marginal (sec:prices). -/
lemma full_left (f : X → ℝ) :
    a.two.E (fun z => f (a.crossPair z).1) = a.fullSide.E f := by
  rw [fullSide,Draw.map_E]
  exact a.two_second fun t r => f (a.full t r)

/-- The second cross prompt has the same full marginal (sec:prices). -/
lemma full_right (f : X → ℝ) :
    a.two.E (fun z => f (a.crossPair z).2) = a.fullSide.E f := by
  rw [fullSide,Draw.map_E]
  exact a.two_first fun t r => f (a.full t r)

/-- Both decoder addresses have the unconditional local mixture. Both physical full roles have
the unconditioned full-prompt law (sec:prices). -/
theorem margins : Origins.Margins a.two a.menu (fun z => a.loc z.1)
    (fun z => a.loc (d.back z.1)) a.crossPair := by
  refine ⟨?_,?_,a.full_left,a.full_right⟩
  · intro f
    rw [a.two_addr (fun z => (a.loc z).line.E f),a.two_back (fun z => (a.loc z).line.E f),
      add_self_div_two]
    exact (d.sample.bind_E (fun z => (a.loc z).line) f).symm
  · intro f
    rw [a.two_addr (fun z => (a.loc z).batch.E f),a.two_back (fun z => (a.loc z).batch.E f),
      add_self_div_two]
    exact (d.sample.bind_E (fun z => (a.loc z).batch) f).symm

end Sampler
#print axioms Sampler.same_cross
#print axioms Sampler.margins
end MIPStar.GapFormal.ScalePrice
