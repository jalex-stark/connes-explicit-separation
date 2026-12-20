import Connes.GapFormal.Simulate
import Connes.GapFormal.Codec
import Connes.GapFormal.Mirrors

/-! Dinur/paper/costproduct.tex and costterminal.tex. Two questions and two
answers in total. On either overflow the verifier uses equal constant summaries. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {n q a : ℕ} {X Y A B I : Type} [Fintype X] [Fintype Y]
  {d : WidthLaw I} (G : Game X Y A B) (c : Codec d X A) (e : Codec d Y B)

/-- This predicate uses only the two question packets and the answer bits (sec:product). -/
def packetTest (l : c.Packet n q) (r : e.Packet n q) (u v : Fin (2^a)) : Bool :=
  match l, r with
  | some x, some y =>
    if c.len x.val ≤ a ∧ e.len y.val ≤ a then
      (G.pow n).V x.val y.val (c.read x.val u) (e.read y.val v)
    else true
  | _, _ => true

/-- The actual capped verifier whose weights count all preimages of each packet pair
(sec:product). -/
def capped (n q a : ℕ) : Game (c.Packet n q) (e.Packet n q) (Fin (2^a)) (Fin (2^a)) :=
  mapped (G.pow n) (c.send q) (e.send q) (packetTest G c e)

/-- A slot must ignore the unused portion of the old answer (sec:product). -/
def Visible : Prop :=
  ∀ x y u v, G.V x y u v = true →
    G.V x y (c.get x (c.put x u)) (e.get y (e.put y v)) = true

/-- Honest strategies run one mirror per trial then write the visible answers. The same local
readout is valid on cells with and without a remote overflow (sec:product). -/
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

/-- The packet test agrees with the power on questions and answers within the caps (sec:product). -/
private lemma good (x : Fin n → X) (y : Fin n → Y)
    (h : ¬(d.excess q a (fun i => c.kind (x i)) ∨ d.excess q a (fun i => e.kind (y i))))
    (u v : Fin (2^a)) :
    packetTest G c e (c.send q x) (e.send q y) u v = (G.pow n).V x y (c.read x u) (e.read y v) := by
  simp only [WidthLaw.excess, not_or, not_lt] at h
  rw [Codec.send, Codec.send, dif_pos h.1.1, dif_pos h.2.1, packetTest]
  exact if_pos ⟨h.1.2,h.2.2⟩

variable [Fintype A] [Fintype B] [Fintype I]

/-- Capping charges four tails to a uniform upper bound on all uncapped plays. The bound is taken
before any supremum (sec:product). -/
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

/-- Deliver the actual CGame with four bit budgets after packing (sec:product). -/
theorem capped_table [Nonempty X] [Nonempty Y] {s b : ℝ} (ht : G.total ≠ 0)
    (hp : Discrete G) (hm : Mirrors G.V) (hv : Visible G c e)
    (hx : push (fun z : X × Y => G.μ z.1 z.2) (fun z => c.kind z.1) = d.p)
    (hy : push (fun z : X × Y => G.μ z.1 z.2) (fun z => e.kind z.2) = d.p)
    (h : d.Tail n q a b) (hs : (G.pow n).qValue ≤ s) :
    ∃ H : CGame, H.coValue = 1 ∧ H.qValue ≤ s + 4 * Real.exp (-b) ∧
      H.nX ≤ 2^(q+1) ∧ H.nY ≤ 2^(q+1) ∧ H.nA = 2^a ∧ H.nB = 2^a := by
  have htp : (capped G c e n q a).total ≠ 0 := by
    rw [capped, mapped_total, Game.total_pow]
    exact pow_ne_zero _ ht
  have hw : Discrete (capped G c e n q a) :=
    Discrete.mapped_game _ _ _ _ (Discrete.power G hp n)
  obtain ⟨H,x,y,u,v,hco,hq⟩ := Discrete.table _ hw
  exact ⟨H,hco.trans (Mirrors.co_one _ (capped_mirrors G c e hm hv n q a) htp),
    hq.trans_le (capped_bound G c e hx hy h hs),
    x.trans_le (c.question_card n q), y.trans_le (e.question_card n q),
    u.trans (Fintype.card_fin _),v.trans (Fintype.card_fin _)⟩

#print axioms capped_mirrors
#print axioms capped_bound
#print axioms capped_table
end MIPStar.GapFormal.Signal
