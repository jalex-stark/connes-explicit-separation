import Connes.GapFormal.ReplyCodec
import Connes.GapFormal.SamplerDetection

/-! Dinur/paper/costprices.tex and costreuse.tex. Keep all compatible
equalities at a visible pair, including all intersection points of two
identical lines and all compatible hidden batch slots (sec:prices). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]

section
variable [Nonempty F]

/-- The incidence and deterministic local functions specifying the trial. The direction index and
the point suffice to reconstruct a line. -/
structure Protocol (X Y F : Type) [Fintype F] where
  lines : Point F → Draw (Line F)
  batches : Draw (Batch F)
  atSlot : Batch F → Fin 12 → Point F
  scalar : Point F → Word F → F
  compress : Batch F → Fin 12 → F → Seven
  last : Pair X Y → Point F → F → F
  total : Report F → F
  eval : F → Report F → F
  hash : Index → Report F → Nine

namespace Protocol
variable (e : Protocol X Y F)

/-- Compute the final point claim from the sampled line readout. -/
def point (i : Pair X Y) (r : Packet F) (b : Reply F) :=
  e.last i r.1 (e.scalar r.1 b.1)

/-- Read two adjacent claims and the corresponding tag from the full reply. -/
def triple (j : Fin 18) (b : Reply F) :=
  ((b.2.2.1.1 j.castSucc,b.2.2.1.1 j.succ),b.2.2.1.2 j)

/-- Compute incoming sum, outgoing evaluation and hash from the short reply. -/
def fields (r : Packet F) (j : Fin 18) (b : Reply F) :=
  ((e.total b.2.2.2,e.eval (r.1 j) b.2.2.2),e.hash r.2 b.2.2.2)

/-- Each compared summary can be observed by all its Boolean coordinates. This also handles a
different number of comparisons at each pair. -/
inductive Edge : Prompt X Y F → Prompt X Y F →
    (Reply F → Bool) → (Reply F → Bool) → Prop
  | P (i : Site X Y) (z : Point F) (v w : Line F)
      (hv : (e.lines z).w v ≠ 0) (hw : (e.lines z).w w ≠ 0) (k : F → Bool) :
      Edge (line i v) (line i w)
        (fun b => k (e.scalar z b.1)) (fun b => k (e.scalar z b.1))
  | J (i : Site X Y) (u : Batch F) (s : Fin 12) (w : Line F)
      (hw : (e.lines (e.atSlot u s)).w w ≠ 0) (k : Seven → Bool) :
      Edge (line i w) (batch i u)
        (fun b => k (e.compress u s (e.scalar (e.atSlot u s) b.1))) (fun b => k (b.2.1 s))
  | A (i : Pair X Y) (r : Packet F) (w : Line F)
      (hw : (e.lines r.1).w w ≠ 0) (k : F → Bool) :
      Edge (line (front i) w) (full i r)
        (fun b => k (e.point i r b)) (fun b => k (b.2.2.1.1 (Fin.last 18)))
  | C (i : Pair X Y) (r : Packet F) (j : Fin 18) (k : (F × F) × Nine → Bool) :
      Edge (full i r) (short i j (past j r.1))
        (fun b => k (triple j b)) (fun b => k (e.fields r j b))
  | B (i : Pair X Y) (r u : Packet F) (k : F → Bool) :
      Edge (full (back i) u) (full i r)
        (fun b => k (b.2.2.1.1 0)) (fun b => k (b.2.2.1.1 0))

/-- All comparisons compatible with this ordered visible pair must pass. -/
def check (x y : Prompt X Y F) (b d : Reply F) : Prop :=
  ∀ f g, e.Edge x y f g → f b = g d

/-- Check both orders of all compatible comparisons. -/
def verify (x y : Prompt X Y F) (b d : Reply F) : Bool :=
  decide (e.check x y b d ∧ e.check y x d b)

omit [Fintype X] [Fintype Y] [Nonempty F] in
/-- Acceptance forces equality for each compatible edge. -/
lemma test {U : Type} {x y : Prompt X Y F} {b d : Reply F}
    {f g : Reply F → U} (h : e.verify x y b d)
    (a : ∀ k : U → Bool, e.Edge x y (fun b => k (f b)) (fun b => k (g b))) :
    f b = g d := by
  have he := (of_decide_eq_true h).1 _ _ (a (fun u => decide (f b = u)))
  simpa only [decide_true,eq_comm (a:=true),decide_eq_true_eq] using he

omit [Fintype X] [Fintype Y] [Nonempty F] in
/-- The visible predicate is symmetric under exchange of players. -/
lemma swap {x y : Prompt X Y F} {b d : Reply F} (h : e.verify x y b d) :
    e.verify y x d b := decide_eq_true (of_decide_eq_true h).symm

end Protocol

end

/-! Dinur/paper/costprices.tex P,J,I,A,C,B. Define the actual six
component laws. Extra entropy prices only change mixture weights (sec:prices). -/
section

/-- A point of positive image mass has a preimage of nonzero weight. -/
lemma preimage {p : Draw X} {f : X → Y} {y : Y} (h : (p.map f).w y ≠ 0) :
    ∃ x, p.w x ≠ 0 ∧ f x = y := by
  by_contra! hn
  apply h
  simp only [Draw.map,push]
  refine sum_eq_zero fun i _ => ?_
  split
  · exact Classical.byContradiction fun hi => hn i hi (by assumption)
  · rfl

/-- Local maps preserve a bound on maximal correlation. -/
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

/-- Line law from a uniformly selected point. -/
def usual := (Draw.uniform (Point F)).bind e.lines
/-- Two independently sampled lines through a common uniform point. -/
def together := (Draw.uniform (Point F)).bind fun z => (e.lines z).product (e.lines z)
/-- A batch paired with a line through a sampled slot. -/
def packed := (e.batches.product (Draw.uniform (Fin 12))).bind fun z =>
  (e.lines (e.atSlot z.1 z.2)).map fun w => (w,z.1)

/-- Attach the same address to each local line and batch experiment. -/
def localTests (i : Site X Y) : LocalTests (Prompt X Y F) where
  line := e.usual.map (line i)
  batch := e.batches.map (batch i)
  P := e.together.map fun z => (line i z.1,line i z.2)
  J := e.packed.map fun z => (line i z.1,batch i z.2)

/-- Independent uniform challenge vector and hash index. -/
def data (F : Type) [Fintype F] [Nonempty F] :=
    (Draw.uniform (Point F)).product (Draw.uniform Index)

variable {L I J : Type} [Fintype I] [Fintype J] [DecidableEq F]
  (d : Decoder.Addresses X Y L L I J Weight F)

/-- Build the sampler using the physical prompt constructors. -/
def sampler : Sampler d.anchors (Prompt X Y F) (Packet F) where
  atAddr := e.localTests
  data := data F
  full := full
  through i r := (e.lines r.1).map (line (front i))
  short i r j := short i j (past j r.1)

/-- Validate the sampler using the two conditional correlation bounds. -/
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

/-- Rational components induce a rational sampler. -/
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

end

/-! Dinur/paper/costtranscript.tex. Splice a past seed and a
fresh vector at the inspection stage. The full question law does not
reveal the stage, and the current challenge is uniform (sec:sums). -/
variable [Nonempty F]

/-- Transport a uniform draw across a finite equivalence. -/
lemma uniform_equiv [Nonempty X] [Nonempty Y] (e : X ≃ Y) (v : Y → ℝ) :
    (Draw.uniform X).E (fun x => v (e x)) = (Draw.uniform Y).E v := by
  simp only [Draw.uniform,Draw.E,← Finset.mul_sum,Fintype.card_congr e,e.sum_comp]

/-- Evaluate the uniform product law by iterated uniform averages. -/
lemma uniform_prod [Nonempty X] [Nonempty Y] (v : X × Y → ℝ) :
    (Draw.uniform (X × Y)).E v =
    (Draw.uniform X).E fun x => (Draw.uniform Y).E fun y => v (x,y) := by
  simp only [Draw.uniform,Draw.E,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    mul_inv,Finset.mul_sum,mul_assoc]

/-- Exchange the order of uniform draws. -/
lemma exchange [Nonempty X] [Nonempty Y] (e : Equiv.Perm (X × Y)) (v : X × Y → ℝ) :
    (Draw.uniform X).E (fun x => (Draw.uniform Y).E (fun y => v (e (x,y)))) =
    (Draw.uniform X).E fun x => (Draw.uniform Y).E (fun y => v (x,y)) := by
  simpa only [uniform_prod] using uniform_equiv e v

/-- Exchange the two suffixes at the selected stage. -/
def shuffle (j : Fin 18) (z : Point F × Point F) : Point F × Point F :=
  (fun i => if i < j then z.2 i else z.1 i,fun i => if i < j then z.1 i else z.2 i)

omit [Fintype F] [Nonempty F] in
/-- Exchanging the suffixes is an involution. -/
lemma shuffle_inv (j : Fin 18) : Function.Involutive (shuffle (F:=F) j) := by
  intro z
  apply Prod.ext <;> funext i <;> by_cases h : i < j <;> simp [shuffle,h]

/-- Splicing a fresh suffix restores the full continuation law. -/
lemma merged (j : Fin 18) (v : Packet F → ℝ) :
    (Draw.uniform (Point F)).E (fun u => (Protocol.data F).E (fun z => v (join j u z))) =
    (Protocol.data F).E v := by
  have e := exchange (Function.Involutive.toPerm _ (shuffle_inv (F:=F) j))
    (fun z => (Draw.uniform Index).E fun b => v (z.2,b))
  simp only [Draw.const] at e
  simp only [Protocol.data,Draw.product_E]
  exact e

/-- Exchange a scalar with the specified coordinate of a challenge vector. -/
def turn (j : Fin 18) (z : F × Point F) : F × Point F :=
  (z.2 j,Function.update z.2 j z.1)

omit [Fintype F] [Nonempty F] in
/-- Exchanging the current challenge twice restores the original sample. -/
lemma turn_inv (j : Fin 18) : Function.Involutive (turn (F:=F) j) := by
  intro z
  simp [turn,Function.update_idem]

/-- The challenge at a fixed coordinate is uniform. -/
lemma present (j : Fin 18) (v : F → ℝ) :
    (Draw.uniform (Point F)).E (fun z => v (z j)) = (Draw.uniform F).E v := by
  have e := exchange (Function.Involutive.toPerm _ (turn_inv (F:=F) j)) (fun z => v z.1)
  change (Draw.uniform F).E (fun _ => (Draw.uniform (Point F)).E fun z => v (z j)) =
    (Draw.uniform F).E fun x => (Draw.uniform (Point F)).E (fun _ => v x) at e
  simpa only [Draw.const] using e

end MIPStar.GapFormal.ScalePrice.Wire
