import Connes.Dinur.BridgeJoin.Predicate
import Connes.GapFormal.Codec
import Connes.GapFormal.Mirrors

/-! Dinur/paper/costproduct.tex, maximum lengths. Simulate the player's
packed strategy by local coarse graining of its ordinary finite POVM (sec:product). -/
noncomputable section
namespace MIPStar.GapFormal.Signal

section
open Finset Connes.Dinur.BridgeJoin
open scoped Classical MatrixOrder
set_option maxHeartbeats 800000

variable {X Y U V A B C D ι κ : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Deterministic postprocessing of one POVM. -/
def localPOVM (P : POVM C ι) (f : C → A) : POVM A ι where
  E := group P.E f
  posSemidef a := Matrix.nonneg_iff_posSemidef.mp
    (group_pos (fun c => (P.posSemidef c).nonneg) f a)
  sum_eq_one := (group_sum P.E f).trans P.sum_eq_one

/-- The old strategy can send its two encoded questions to the packed strategy, then decode the
answers independently. -/
def simulate (S : QStrategy U V C D ι κ) (x : X → U) (y : Y → V)
    (f : X → C → A) (g : Y → D → B) : QStrategy X Y A B ι κ where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice i := localPOVM (S.alice (x i)) (f i)
  bob j := localPOVM (S.bob (y j)) (g j)

/-- The mass of a single atom restricted by a test. -/
private lemma atom [DecidableEq A] [DecidableEq B] (u : A) (v : B) (p : ℝ)
    (t : A → B → Bool) :
    mass (fun a b => if u = a ∧ v = b then p else 0) t = if t u v then p else 0 := by
  simpa only [true_and, if_true, mul_ite, mul_one, mul_zero] using mass_atom True u v p t

/-- Push the event through both local readouts when evaluating the simulated play. -/
theorem simulate_mass (S : QStrategy U V C D ι κ) (x : X → U) (y : Y → V)
    (f : X → C → A) (g : Y → D → B) (i : X) (j : Y) (t : A → B → Bool) :
    mass ((simulate S x y f g).corr i j) t =
      mass (S.corr (x i) (y j)) (fun c d => t (f i c) (g j d)) := by
  have h : (simulate S x y f g).corr i j = fun a b =>
      ∑ c, ∑ d, if f i c = a ∧ g j d = b then S.corr (x i) (y j) c d else 0 := by
    funext a b
    exact group_pair S.ψ (S.alice (x i)).E (S.bob (y j)).E (f i) (g j) a b
  rw [h]
  simp only [mass_sum, atom]
  rfl

/-- Every Boolean event has probability between zero and one. -/
lemma event_bounds {p : Corr U V C D} (hp : Corr.IsProb p) (i : U) (j : V)
    (t : C → D → Bool) : mass (p i j) t ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun c _ => sum_nonneg fun d _ => by
      split <;> [exact hp.nonneg ..; exact le_rfl]
  · rw [← hp.sum_eq_one i j]
    exact sum_le_sum fun c _ => sum_le_sum fun d _ => by
      split <;> [exact le_rfl; exact hp.nonneg ..]

variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

/-- Pointwise simulation on every good pair. Overflow is charged exactly once per pair, with no
reference to which answers were produced. -/
theorem simulate_bound (G : Game X Y A B) (x : X → U) (y : Y → V)
    (test : U → V → C → D → Bool) (f : X → C → A) (g : Y → D → B)
    (bad : X → Y → Prop)
    (same : ∀ i j, ¬bad i j → ∀ c d, test (x i) (y j) c d = G.V i j (f i c) (g j d))
    (S : QStrategy U V C D ι κ) :
    (mapped G x y test).winProb S.corr ≤ G.winProb (simulate S x y f g).corr +
      avg G (fun i j => if bad i j then 1 else 0) := by
  change avg (mapped G x y test) (fun u v => mass (S.corr u v) (test u v)) ≤
    avg G (fun i j => mass ((simulate S x y f g).corr i j) (G.V i j)) + _
  rw [mapped_avg, ← avg_add]
  apply avg_mono
  intro i j
  by_cases hb : bad i j
  · rw [if_pos hb]
    exact (event_bounds S.corr_isProb _ _ _).2.trans (le_add_of_nonneg_left
      (event_bounds (simulate S x y f g).corr_isProb i j _).1)
  · rw [if_neg hb, add_zero, simulate_mass, funext (fun c => funext (same i j hb c))]

end

/-! Dinur/paper/costproduct.tex and costterminal.tex. Two questions and two
answers in total. On either overflow the verifier uses equal constant summaries (sec:product). -/
section
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {n q a : ℕ} {X Y A B I : Type} [Fintype X] [Fintype Y]
  {d : WidthLaw I} (G : Game X Y A B) (c : Codec d X A) (e : Codec d Y B)

/-- This predicate uses only the two question packets and the answer bits. -/
def packetTest (l : c.Packet n q) (r : e.Packet n q) (u v : Fin (2^a)) : Bool :=
  match l, r with
  | some x, some y =>
    if c.len x.val ≤ a ∧ e.len y.val ≤ a then
      (G.pow n).V x.val y.val (c.read x.val u) (e.read y.val v)
    else true
  | _, _ => true

/-- The actual capped verifier whose weights count all preimages of each packet pair. -/
def capped (n q a : ℕ) : Game (c.Packet n q) (e.Packet n q) (Fin (2^a)) (Fin (2^a)) :=
  mapped (G.pow n) (c.send q) (e.send q) (packetTest G c e)

/-- A slot must ignore the unused portion of the old answer. -/
def Visible : Prop :=
  ∀ x y u v, G.V x y u v = true →
    G.V x y (c.get x (c.put x u)) (e.get y (e.put y v)) = true

/-- Honest strategies run one mirror per trial then write the visible answers. The same local
readout is valid on cells with and without a remote overflow. -/
theorem capped_mirrors [Nonempty X] [Nonempty Y] (h : Mirrors G.V) (hh : Visible G c e)
    (n q a : ℕ) : Mirrors (capped G c e n q a).V := by
  obtain ⟨Z,D,_,R,l,r,f,g,win⟩ := h
  let x (p : c.Packet n q) : Fin n → X :=
    p.elim (fun _ => Classical.arbitrary X) Subtype.val
  let y (p : e.Packet n q) : Fin n → Y :=
    p.elim (fun _ => Classical.arbitrary Y) Subtype.val
  refine ⟨_,_,inferInstance,R.pow n,fun p i => l (x p i),fun p i => r (y p i),
    fun p u => c.write a (x p) (fun i => f (x p i) (u i)),
    fun p v => e.write a (y p) (fun i => g (y p i) (v i)),?_⟩
  rintro (_ | ⟨s,hs⟩) (_ | ⟨t,ht⟩) u v hpos
  · rfl
  · rfl
  · rfl
  change packetTest G c e (some ⟨s,hs⟩) (some ⟨t,ht⟩)
    (c.write a s (fun i => f (s i) (u i))) (e.write a t (fun i => g (t i) (v i))) = true
  rw [packetTest]
  split
  · rename_i hlen
    rw [c.read_write s hlen.1, e.read_write t hlen.2]
    exact decide_eq_true (fun i => hh _ _ _ _ (win _ _ _ _ (R.proj hpos i)))
  · rfl

/-- The packet test agrees with the power on questions and answers within the caps. -/
private lemma good (x : Fin n → X) (y : Fin n → Y)
    (h : ¬(d.excess q a (fun i => c.kind (x i)) ∨ d.excess q a (fun i => e.kind (y i))))
    (u v : Fin (2^a)) :
    packetTest G c e (c.send q x) (e.send q y) u v = (G.pow n).V x y (c.read x u) (e.read y v) := by
  simp only [WidthLaw.excess, not_or, not_lt] at h
  rw [Codec.send, Codec.send, dif_pos h.1.1, dif_pos h.2.1, packetTest]
  exact if_pos ⟨h.1.2,h.2.2⟩

variable [Fintype A] [Fintype B] [Fintype I]

/-- Capping charges four tails to a uniform upper bound on all uncapped plays. The bound is taken
before any supremum. -/
theorem capped_bound {s b : ℝ}
    (hx : push (fun z : X × Y => G.μ z.1 z.2) (fun z => c.kind z.1) = d.p)
    (hy : push (fun z : X × Y => G.μ z.1 z.2) (fun z => e.kind z.2) = d.p)
    (h : d.Tail n q a b) (hs : (G.pow n).qValue ≤ s) :
    (capped G c e n q a).qValue ≤ s + 4 * Real.exp (-b) := by
  have hn := (Game.qValue_nonneg _).trans hs
  apply Game.qValue_le _ (by positivity)
  intro ι κ _ _ _ _ S
  refine (simulate_bound (G.pow n) (c.send q) (e.send q) (packetTest G c e)
    (c.read (a:=a)) (e.read (a:=a)) (fun x y =>
      d.excess q a (fun i => c.kind (x i)) ∨ d.excess q a (fun i => e.kind (y i)))
      (good G c e) S).trans ?_
  refine add_le_add (((G.pow n).le_qValue _).trans hs) (le_trans ?_ (d.four G _ _ hx hy h))
  apply avg_mono
  intro l r
  split_ifs <;> exact le_rfl

end

/-! Dinur/paper/costterminal.tex. Specify the final verifier by an actual
finite description, using one common scaling of the integer weights.
Every conclusion refers to this particular table (sec:terminal). -/
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {X Y A B : Type}

/-- Choice of an exact integer realization before any relabelling. -/
structure IntegerWeights (G : Game X Y A B) where
  c : ℝ
  w : X → Y → ℕ
  hn : c ≠ 0
  eq : ∀ x y, G.w x y = c * w x y

/-- Choose a common integer realization of the discrete weights. -/
def weights (G : Game X Y A B) (h : Discrete G) : IntegerWeights G :=
  Classical.choice <| by
    obtain ⟨c,w,hn,he⟩ := h
    exact ⟨⟨c,w,hn,he⟩⟩

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The integer table built from a weighted finite verifier. -/
def encodeGame (G : Game X Y A B) (h : Discrete G) :=
  describe G (weights G h).w (Fintype.equivFin X) (Fintype.equivFin Y)
    (Fintype.equivFin A) (Fintype.equivFin B)

/-- Passing to the integer table preserves both suprema. -/
theorem encode_values (G : Game X Y A B) (h : Discrete G) :
    (encodeGame G h).coValue = G.coValue ∧ (encodeGame G h).qValue = G.qValue := by
  let e := describe_labels G (weights G h).w (Fintype.equivFin X) (Fintype.equivFin Y)
    (Fintype.equivFin A) (Fintype.equivFin B) (weights G h).hn (weights G h).eq
  exact ⟨e.co_eq.symm,e.q_eq.symm⟩

end MIPStar.GapFormal.Signal
