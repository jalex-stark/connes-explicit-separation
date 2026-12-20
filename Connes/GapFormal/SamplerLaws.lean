import Connes.GapFormal.SamplerPair

/-! Dinur/paper/costprices.tex. Recover the joint test marginals before
conditioning on any measurements. -/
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


/-- Two independent draws from the same law are exchangeable (sec:prices). -/
lemma self_swap (p : Draw X) (f : X × X → ℝ) :
    (p.product p).E (fun z => f z.swap)=(p.product p).E f := by
  rw [Draw.product_E,Draw.product_E]
  exact p.flip p (fun i j => f (j,i))

/-- Recover the physical pilot by averaging local batch pairs (sec:prices). -/
lemma pilot (f : X × X → ℝ) :
    (fair a.menu.I).E f = d.sample.E fun i => (a.loc i).I.E f := by
  simp only [menu,fair_E,Draw.bind_E,LocalTests.I,self_swap,add_self_div_two]

/-- Recover the measured line and batch law from its two oriented local draws (sec:prices). -/
lemma batch (f : X × X → ℝ) :
    (fair a.menu.J).E f = d.sample.E fun i => (fair (a.loc i).J).E f := by
  simp only [menu,fair_E,Draw.bind_E,div_eq_mul_inv,d.sample.scale',d.sample.add]

variable {a} (h : a.Valid)
include h

/-- The local two-line test averages to the physical P law (sec:prices). -/
lemma Valid.line (f : X × X → ℝ) :
    (fair a.menu.P).E f = d.sample.E fun i => (a.loc i).P.E f := by
  simp only [menu,fair_E,Draw.bind_E,loc,h.swap,add_self_div_two]

/-- Validity of the sampler implies validity at each selected anchor (sec:prices). -/
lemma Valid.loc (z : T) : (a.loc z).Valid := h.localLaw _

/-- Verify all six physical role marginals (sec:prices). -/
theorem Valid.menu_valid : a.menu.Valid := by
  constructor
  · constructor <;> intro f
    · simp only [menu,Draw.bind_E,(h.loc _).lines.left]
    · simp only [menu,Draw.bind_E,(h.loc _).lines.right]
  · constructor <;> intro f
    · simp only [menu,Draw.bind_E,(h.loc _).batches.left]
    · simp only [menu,Draw.bind_E,(h.loc _).batches.right]
  · constructor <;> intro f <;>
      simp only [menu,LocalTests.I,Draw.bind_E,Draw.product_E,Draw.const]
  · constructor <;> intro f <;>
      simp only [menu,inspectLine,tape,Draw.bind_E,Draw.map_E,Draw.product_E,
        h.throughLaw,fullSide,Draw.const]
  · constructor <;> intro f <;>
      simp only [menu,inspectStage,shortSide,fullSide,Draw.map_E,Draw.product_E,Draw.const]
  · intro f
    rw [a.same_cross]
    exact a.full_left _

end Sampler
#print axioms Sampler.pilot
#print axioms Sampler.Valid.line
#print axioms Sampler.Valid.menu_valid
end MIPStar.GapFormal.ScalePrice
