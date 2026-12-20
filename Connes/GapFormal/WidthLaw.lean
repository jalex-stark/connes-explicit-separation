import Connes.GapFormal.Samples
import Connes.GapFormal.Laws
import Connes.Dinur.SlotTail

/-! Dinur/paper/costproduct.tex, maximum lengths. The four tails are computed
from one-trial marginals. They need no conditioning on the strategy or success. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur.Packing
open scoped Classical
set_option maxHeartbeats 800000

variable {n : ℕ} {X Y A B I : Type} [Fintype X] [Fintype Y] [Fintype I]

omit [Fintype I] in
/-- The distribution of a tuple of local functions under the product law (sec:product). -/
lemma push_pi (p : X → ℝ) (x : X → I) (i : Fin n → I) :
    push (fun a : Fin n → X => ∏ k, p (a k)) (fun a k => x (a k)) i =
      ∏ k, push p x (i k) := by
  unfold push
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases he : (fun k => x (a k)) = i
  · rw [if_pos he]
    exact prod_congr rfl fun k _ => (if_pos (congrFun he k)).symm
  rw [if_neg he]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp he
  exact (prod_eq_zero (mem_univ k) (if_neg hk)).symm

/-- A one-letter marginal identity identifies the exact overflow probability (sec:product). -/
lemma width_event [Fintype A] [Fintype B] (G : Game X Y A B) (x : X × Y → I)
    {p : I → ℝ} (hp : push (fun z : X × Y => G.μ z.1 z.2) x = p)
    (w : I → ℝ) (cap : ℝ) :
    avg (G.pow n) (fun a b => if cap < ∑ k, w (x (a k,b k)) then 1 else 0) =
      overflow n p w cap := by
  let f (z : Fin n → I) : ℝ := if cap < ∑ k, w (z k) then 1 else 0
  let r (z : X × Y) := G.μ z.1 z.2
  have e := push_expect (fun a : Sample n X Y => ∏ k, r (a k))
    (fun a k => x (a k)) f
  simp only [push_pi, show push r x = p from hp] at e
  have h := expect_split G (fun a : Sample n X Y => f (fun k => x (a k)))
  change (∑ a : Sample n X Y, (∏ k, r (a k)) * f (fun k => x (a k))) =
    avg (G.pow n) (fun a b => f (fun k => x (a k,b k))) at h
  change avg (G.pow n) (fun a b => f (fun k => x (a k,b k))) = _
  rw [← h, ← e]
  simp only [overflow, f, mul_ite, mul_one, mul_zero]

/-- Distribution of the pair of bit lengths for one physical player. The two player marginals may
be equal with arbitrary dependence within a trial (sec:product). -/
structure WidthLaw (I : Type) where
  p : I → ℝ
  ask : I → ℕ
  reply : I → ℕ

namespace WidthLaw
variable (d : WidthLaw I)

/-- Per-side overflow estimate before any union bound (sec:product). -/
def Tail (n q a : ℕ) (b : ℝ) : Prop :=
  overflow n d.p (fun i => d.ask i) q ≤ Real.exp (-b) ∧
  overflow n d.p (fun i => d.reply i) a ≤ Real.exp (-b)

/-- Exceeding either cap on this side. The reserved flag bit is not charged to q (sec:product). -/
abbrev excess (q a : ℕ) (z : Fin n → I) : Prop :=
  q < ∑ k, d.ask (z k) ∨ a < ∑ k, d.reply (z k)

/-- Bound the indicator of a union by the sum of two indicators (sec:product). -/
private lemma union_two (P Q : Prop) [Decidable P] [Decidable Q]
    [Decidable (P ∨ Q)] :
    (if P ∨ Q then (1:ℝ) else 0) ≤ (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases h : P <;> by_cases k : Q <;> simp [h,k]

variable [Fintype A] [Fintype B] (G : Game X Y A B)
  {q a : ℕ} {b : ℝ}

/-- A single marginal identity handles both questions and answers (sec:product). -/
lemma one_side (x : X × Y → I)
    (h : push (fun z : X × Y => G.μ z.1 z.2) x = d.p) (t : d.Tail n q a b) :
    avg (G.pow n) (fun l r => if d.excess q a (fun k => x (l k,r k)) then 1 else 0)
      ≤ Real.exp (-b) + Real.exp (-b) := by
  have bound (w : I → ℕ) (c : ℕ) :
      avg (G.pow n) (fun l r => if c < ∑ k, w (x (l k,r k)) then 1 else 0) =
        overflow n d.p (fun i => w i) c := by
    simpa only [← Nat.cast_sum, Nat.cast_lt] using
      width_event (n:=n) G x h (fun i => w i) c
  unfold excess
  refine le_trans (avg_mono (G.pow n) (fun l r => union_two _ _)) ?_
  rw [avg_add, bound, bound]
  exact add_le_add t.1 t.2

/-- Four upper tails on the actual joint law, without any independence assumption between
question width and answer width or between players (sec:product). -/
theorem four (x : X → I) (y : Y → I)
    (hx : push (fun z : X × Y => G.μ z.1 z.2) (fun z => x z.1) = d.p)
    (hy : push (fun z : X × Y => G.μ z.1 z.2) (fun z => y z.2) = d.p)
    (t : d.Tail n q a b) :
    avg (G.pow n) (fun l r =>
      if d.excess q a (fun k => x (l k)) ∨ d.excess q a (fun k => y (r k)) then 1 else 0)
      ≤ 4 * Real.exp (-b) := by
  refine le_trans (avg_mono (G.pow n) (fun l r => union_two _ _)) ?_
  rw [avg_add]
  have s := add_le_add (d.one_side G _ hx t) (d.one_side G _ hy t)
  exact s.trans_eq (by ring)

#print axioms four
end WidthLaw
#print axioms push_pi
#print axioms width_event
end MIPStar.GapFormal.Signal
