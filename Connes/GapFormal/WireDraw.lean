import Connes.GapFormal.WireRules

/-! Dinur/paper/costprices.tex P,J,I,A,C,B. Define the actual six
component laws. Extra entropy prices only change mixture weights. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
/-- A point of positive image mass has a preimage of nonzero weight (sec:prices). -/
lemma preimage {p : Draw X} {f : X → Y} {y : Y} (h : (p.map f).w y ≠ 0) :
    ∃ x, p.w x ≠ 0 ∧ f x = y := by
  by_contra! hn
  apply h
  simp only [Draw.map,push]
  refine sum_eq_zero fun i _ => ?_
  split
  · exact Classical.byContradiction fun hi => hn i hi (by assumption)
  · rfl

/-- Local maps preserve a bound on maximal correlation (sec:prices). -/
lemma transported {Z U : Type} [Fintype Z] [Fintype U] {p : Draw X}
    {q : Draw Y} {r : Draw (X × Y)} {s : ℝ} (h : Coupled p q r s) (f : X → Z) (g : Y → U) :
    Coupled (p.map f) (q.map g) (r.map fun z => (f z.1,g z.2)) s := by
  constructor
  · intro v
    simp only [Draw.map_E]
    exact h.left fun x => v (f x)
  · intro v
    simp only [Draw.map_E]
    exact h.right fun y => v (g y)
  · intro u v a ha
    simpa only [Moving.variance,Draw.map_E] using
      h.cov (fun x => u (f x)) (fun y => v (g y)) a ha

namespace Protocol
variable [Nonempty F] (e : Protocol X Y F)

/-- Line law from a uniformly selected point (sec:prices). -/
def usual := (Draw.uniform (Point F)).bind e.lines
/-- Two independently sampled lines through a common uniform point (sec:prices). -/
def together := (Draw.uniform (Point F)).bind fun z => (e.lines z).product (e.lines z)
/-- A batch paired with a line through a sampled slot (sec:prices). -/
def packed := (e.batches.product (Draw.uniform (Fin 12))).bind fun z =>
  (e.lines (e.atSlot z.1 z.2)).map fun w => (w,z.1)

/-- Attach the same address to each local line and batch experiment (sec:prices). -/
def localTests (i : Site X Y) : LocalTests (Prompt X Y F) where
  line := e.usual.map (line i)
  batch := e.batches.map (batch i)
  P := e.together.map fun z => (line i z.1,line i z.2)
  J := e.packed.map fun z => (line i z.1,batch i z.2)

/-- Independent uniform challenge vector and hash index (sec:prices). -/
def data (F : Type) [Fintype F] [Nonempty F] :=
    (Draw.uniform (Point F)).product (Draw.uniform Index)

variable {L I J : Type} [Fintype I] [Fintype J] [DecidableEq F]
  (d : Decoder.Addresses X Y L L I J Weight F)

/-- Build the sampler using the physical prompt constructors (sec:prices). -/
def sampler : Sampler d.anchors (Prompt X Y F) (Packet F) where
  atAddr := e.localTests
  data := data F
  full := full
  through i r := (e.lines r.1).map (line (front i))
  short i r j := short i j (past j r.1)

/-- Validate the sampler using the two conditional correlation bounds (sec:prices). -/
theorem valid (hp : Coupled e.usual e.usual e.together W.s₀)
    (hj : Coupled e.usual e.batches e.packed W.sj) : (e.sampler d).Valid := by
  constructor
  · exact fun i => ⟨transported hp (line i) (line i),transported hj (line i) (batch i)⟩
  · intro i v
    simp only [sampler,localTests,Draw.map_E,together,Draw.bind_E,Draw.product_E]
    exact Draw.cong _ fun z => (e.lines z).flip (e.lines z)
      (fun x y => v (line i y,line i x))
  · intro i v
    simp only [sampler,Sampler.loc,localTests,usual,data,Draw.map_E,Draw.product_E,
      Draw.const,Draw.bind_E]
    rfl

/-- Rational components induce a rational sampler (sec:prices). -/
theorem rational (hd : FiniteOdds d.anchors.sample)
    (hl : ∀ z, FiniteOdds (e.lines z)) (hb : FiniteOdds e.batches) :
    (e.sampler d).Rational := by
  refine ⟨hd,(FiniteOdds.uniform _).product (FiniteOdds.uniform _),?_,?_,?_,?_,?_⟩
  · exact fun i => ((FiniteOdds.uniform _).bind hl).map _
  · exact fun i => hb.map _
  · exact fun i => ((FiniteOdds.uniform _).bind fun z => (hl z).product (hl z)).map _
  · exact fun i => ((hb.product (FiniteOdds.uniform _)).bind fun z =>
      (hl (e.atSlot z.1 z.2)).map (fun w => (w,z.1))).map _
  · exact fun i r => (hl r.1).map _

end Protocol
#print axioms transported
#print axioms Protocol.sampler
#print axioms Protocol.valid
#print axioms Protocol.rational
end MIPStar.GapFormal.ScalePrice.Wire
