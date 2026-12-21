import Connes.GapFormal.FactorsSample
import Connes.GapFormal.Laws
import Connes.Dinur.SlotTail

/-! Dinur/paper/costproduct.tex, maximum lengths. The four tails are computed
from one-trial marginals. They need no conditioning on the strategy or success (sec:product). -/
noncomputable section
namespace MIPStar.GapFormal.Signal

section
open Independent (expect_split)
open Finset Connes.Dinur.Packing
open scoped Classical
set_option maxHeartbeats 800000

variable {n : ℕ} {X Y A B I : Type} [Fintype X] [Fintype Y] [Fintype I]

omit [Fintype I] in
/-- The distribution of a tuple of local functions under the product law. -/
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

/-- A one-letter marginal identity identifies the exact overflow probability. -/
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
  have h := expect_split (copies n G) (fun a : Sample n X Y => f (fun k => x (a k)))
  change (∑ a : Sample n X Y, (∏ k, r (a k)) * f (fun k => x (a k))) =
    avg (G.pow n) (fun a b => f (fun k => x (a k,b k))) at h
  change avg (G.pow n) (fun a b => f (fun k => x (a k,b k))) = _
  rw [← h, ← e]
  simp only [overflow, f, mul_ite, mul_one, mul_zero]

/-- Distribution of the pair of bit lengths for one physical player. The two player marginals may
be equal with arbitrary dependence within a trial. -/
structure WidthLaw (I : Type) where
  p : I → ℝ
  ask : I → ℕ
  reply : I → ℕ

namespace WidthLaw
variable (d : WidthLaw I)

/-- Per-side overflow estimate before any union bound. -/
def Tail (n q a : ℕ) (b : ℝ) : Prop :=
  overflow n d.p (fun i => d.ask i) q ≤ Real.exp (-b) ∧
  overflow n d.p (fun i => d.reply i) a ≤ Real.exp (-b)

/-- Exceeding either cap on this side. The reserved flag bit is not charged to q. -/
abbrev excess (q a : ℕ) (z : Fin n → I) : Prop :=
  q < ∑ k, d.ask (z k) ∨ a < ∑ k, d.reply (z k)

/-- Bound the indicator of a union by the sum of two indicators. -/
private lemma union_two (P Q : Prop) [Decidable P] [Decidable Q]
    [Decidable (P ∨ Q)] :
    (if P ∨ Q then (1:ℝ) else 0) ≤ (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases h : P <;> by_cases k : Q <;> simp [h,k]

variable [Fintype A] [Fintype B] (G : Game X Y A B)
  {q a : ℕ} {b : ℝ}

/-- A single marginal identity handles both questions and answers. -/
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
question width and answer width or between players. -/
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

end WidthLaw

end

/-! Dinur/paper/costproduct.tex, maximum lengths. Abstract the in-order
padded question list by the actual list when it fits and a single overflow
symbol otherwise. Count its alphabet using the Kraft sum. Answer packets
are an injection of the dependent product of the individual reply alphabets (sec:product). -/
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {n q a : ℕ} {I X A : Type}

/-- One local prompt format and the bits of the answer that are actually read. -/
structure Codec (d : WidthLaw I) (X A : Type) [Fintype X] where
  kind : X → I
  kraft : ∑ x, ((2:ℝ)⁻¹)^(d.ask (kind x)) ≤ 1
  put : ∀ x, A → Fin (2 ^ d.reply (kind x))
  get : ∀ x, Fin (2 ^ d.reply (kind x)) → A

/-- Apply the Kraft bound to all strings whose total length fits the cap. -/
private lemma kraft_product [Fintype X] (w : X → ℕ)
    (h : ∑ x, ((2:ℝ)⁻¹)^(w x) ≤ 1) (n q : ℕ) :
    Fintype.card {x : Fin n → X // ∑ k, w (x k) ≤ q} ≤ 2^q := by
  let f (x : Fin n → X) := ((2:ℝ)⁻¹) ^ (∑ k, w (x k))
  have hf (x) : 0 ≤ f x := by unfold f; positivity
  let p (x : Fin n → X) := ∑ k, w (x k) ≤ q
  have total : (∑ x, f x) ≤ 1 := by
    have t := pow_le_pow_left₀ (show 0 ≤ ∑ x, ((2:ℝ)⁻¹)^(w x) from
      sum_nonneg fun _ _ => by positivity) h n
    simpa only [Fintype.sum_pow, prod_pow_eq_pow_sum, one_pow, f] using t
  have bound : (∑ x : {x // p x}, f x.1) ≤ 1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype p f] at total
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)).trans total
  have e : (Fintype.card {x // p x} : ℝ) ≤ 2^q := by
    calc
      _ = ∑ _ : {x // p x}, (1:ℝ) := by simp
      _ ≤ ∑ x : {x // p x}, (2:ℝ)^q * f x.1 := by
        apply sum_le_sum
        intro x _
        rw [show f x.1 = ((2:ℝ)^(∑ k, w (x.1 k)))⁻¹ by simp only [f, inv_pow],
          ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) x.2
      _ ≤ 2^q := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) bound
  exact_mod_cast e

namespace Codec
variable [Fintype X] {d : WidthLaw I} (c : Codec d X A)

/-- Per-message answer length. -/
def len (x : Fin n → X) := ∑ k, d.reply (c.kind (x k))

/-- The overflow symbol and every possible padded question that fits. -/
abbrev Packet (n q : ℕ) :=
  Option {x : Fin n → X // ∑ k, d.ask (c.kind (x k)) ≤ q}

/-- Count the actual question payloads before adjoining the overflow flag
of sec:scaleprice. This uses Kraft's inequality on all n slots. -/
theorem fits_card (n q : ℕ) :
    Fintype.card {x : Fin n → X // ∑ i, d.ask (c.kind (x i)) ≤ q} ≤ 2^q :=
  kraft_product (fun x => d.ask (c.kind x)) c.kraft n q

/-- The extra bit in the question budget suffices for the flag. -/
theorem question_card (n q : ℕ) : Fintype.card (c.Packet n q) ≤ 2^(q+1) := by
  unfold Packet
  rw [Fintype.card_option, pow_succ]
  have h := c.fits_card n q
  have hp : 0 < (2:ℕ)^q := by positivity
  omega

/-- Concatenate the questions in order and set the flag on overflow. -/
def send (q : ℕ) (x : Fin n → X) : c.Packet n q :=
  if h : ∑ k, d.ask (c.kind (x k)) ≤ q then some ⟨x,h⟩ else none

/-- The reply alphabets are allowed to depend on the questions. -/
abbrev Replies (x : Fin n → X) := ∀ k, Fin (2 ^ d.reply (c.kind (x k)))

/-- Default visible answer tuple when the reply exceeds its cap. -/
def blank (x : Fin n → X) : c.Replies x := fun _ => ⟨0,by positivity⟩

/-- The reply alphabet has one binary factor for each transmitted bit. -/
theorem answer_card (x : Fin n → X) : Fintype.card (c.Replies x) = 2^c.len x := by
  unfold Replies
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, prod_pow_eq_pow_sum, len]

/-- Any enumeration into the fixed-width strings works, including padding the concatenated bits
with zeros. Decoding uses the same enumeration. -/
def pack (x : Fin n → X) (h : c.len x ≤ a) : c.Replies x ↪ Fin (2^a) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [c.answer_card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) h))

/-- Encode a fitting visible tuple and send zero on overflow. -/
def write (a : ℕ) (x : Fin n → X) (u : Fin n → A) : Fin (2^a) :=
  if h : c.len x ≤ a then c.pack x h (fun i => c.put (x i) (u i)) else ⟨0,by positivity⟩

/-- Decode a packet using the question-dependent reply alphabet and default tuple. -/
def read (x : Fin n → X) (t : Fin (2^a)) : Fin n → A :=
  letI : Nonempty (c.Replies x) := ⟨c.blank x⟩
  let v := if h : c.len x ≤ a then Function.invFun (c.pack x h) t else c.blank x
  fun i => c.get (x i) (v i)

/-- Honest readback recovers all the individual visible answers. -/
theorem read_write (x : Fin n → X) (h : c.len x ≤ a) (u : Fin n → A) :
    c.read x (c.write a x u) = fun k => c.get (x k) (c.put (x k) (u k)) := by
  letI : Nonempty (c.Replies x) := ⟨c.blank x⟩
  have he := Function.leftInverse_invFun (c.pack x h).injective (fun i => c.put (x i) (u i))
  simp only [read, write, dif_pos h, he]

end Codec

end MIPStar.GapFormal.Signal
