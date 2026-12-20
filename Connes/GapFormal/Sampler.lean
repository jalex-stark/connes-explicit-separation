import Connes.GapFormal.AnchorGap

/-! Dinur/paper/costprices.tex, tests P,J,I,A,C,B. All oriented
pairs come from one address law and the same conditional line draws. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype T]
  [Fintype X] [Fintype D] [Fintype R] {d : Anchors A T L F}


/-- R contains the fresh challenge vector and the independent hash. The prefix map forgets this
hash and all current and later challenges. The other address and all shared weights are included
in T (sec:prices). -/
structure Sampler (d : Anchors A T L F) (X R : Type) [Fintype X] [Fintype R] where
  atAddr : A → LocalTests X
  data : Draw R
  full : T → R → X
  through : T → R → Draw X
  short : T → R → Fin 18 → X

namespace Sampler
variable (a : Sampler d X R)

/-- Local tests at the selected address (sec:prices). -/
def loc (z : T) := a.atAddr (d.addr z)

/-- Joint draw of the comparison prompt and one continuation (sec:prices). -/
def tape := d.sample.product a.data
/-- Uniform choice among the eighteen prefix stages (sec:prices). -/
def stages := Draw.uniform (Fin 18)
/-- Induced law of one complete transcript prompt (sec:prices). -/
def fullSide := a.tape.map fun z => a.full z.1 z.2
/-- Induced law of one short prompt at a random stage (sec:prices). -/
def shortSide := (a.tape.product stages).map fun z => a.short z.1.1 z.1.2 z.2
/-- Pair a sampled line with the corresponding complete transcript (sec:prices). -/
def inspectLine : Draw (X × X) :=
  a.tape.bind fun z => (a.through z.1 z.2).map fun x => (x,a.full z.1 z.2)
/-- Pair a full prompt with its prefix at the selected stage (sec:prices). -/
def inspectStage : Draw (X × X) :=
  (a.tape.product stages).map fun z => (a.full z.1.1 z.1.2,a.short z.1.1 z.1.2 z.2)

/-- In the cross comparison, the first decoder on the left predicts the first address. That
address's full prompt must go to the right (sec:prices). -/
def two := d.sample.product (a.data.product a.data)
/-- Build the full prompts of a cross test from two continuations (sec:prices). -/
def crossPair (z : T × R × R) := (a.full (d.back z.1) z.2.2,a.full z.1 z.2.1)
/-- Joint draw for the cross comparison (sec:prices). -/
def cross := a.two.map a.crossPair

/-- Assemble the six role laws and their four prompt marginals (sec:prices). -/
def menu : Menu X where
  side
    | .line => d.sample.bind fun z => (a.loc z).line
    | .batch => d.sample.bind fun z => (a.loc z).batch
    | .full => a.fullSide
    | .short => a.shortSide
  P := d.sample.bind fun z => (a.loc z).P
  J := d.sample.bind fun z => (a.loc z).J
  I := d.sample.bind fun z => (a.loc z).I
  A := a.inspectLine
  C := a.inspectStage
  B := a.cross

/-- Local test validity and consistency of the line marginal across continuations (sec:prices). -/
structure Valid : Prop where
  localLaw : ∀ i, (a.atAddr i).Valid
  swap : ∀ i f, (a.atAddr i).P.E (fun z => f z.swap) = (a.atAddr i).P.E f
  throughLaw : ∀ t f, a.data.E (fun r => (a.through t r).E f) = (a.loc t).line.E f

/-- Rationality conditions on the finite draws used in the sampler (sec:prices). -/
structure Rational : Prop where
  sample : FiniteOdds d.sample
  data : FiniteOdds a.data
  line : ∀ i, FiniteOdds (a.atAddr i).line
  batch : ∀ i, FiniteOdds (a.atAddr i).batch
  p : ∀ i, FiniteOdds (a.atAddr i).P
  j : ∀ i, FiniteOdds (a.atAddr i).J
  through : ∀ z r, FiniteOdds (a.through z r)

/-- Pass rationality of the component draws to the physical menu (sec:prices). -/
theorem Rational.odds {a : Sampler d X R} (h : a.Rational) : a.menu.Rational := by
  have ht := h.sample.product h.data
  have hs := ht.product (FiniteOdds.uniform (Fin 18))
  constructor
  · intro i
    cases i
    · exact h.sample.bind fun _ => h.line _
    · exact h.sample.bind fun _ => h.batch _
    · exact ht.map _
    · exact hs.map _
  · exact h.sample.bind fun _ => h.p _
  · exact h.sample.bind fun _ => h.j _
  · exact h.sample.bind fun _ => (h.batch _).product (h.batch _)
  · exact ht.bind fun z => (h.through z.1 z.2).map _
  · exact hs.map _
  · exact (h.sample.product (h.data.product h.data)).map _

end Sampler
#print axioms Sampler.menu
#print axioms Sampler.Rational.odds
end MIPStar.GapFormal.ScalePrice
