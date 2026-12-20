import Connes.GapFormal.WidthLaw

/-! Dinur/paper/costproduct.tex, maximum lengths. Abstract the in-order
padded question list by the actual list when it fits and a single overflow
symbol otherwise. Count its alphabet using the Kraft sum. Answer packets
are an injection of the dependent product of the individual reply alphabets. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {n q a : ℕ} {I X A : Type}

/-- One local prompt format and the bits of the answer that are actually read (sec:product). -/
structure Codec (d : WidthLaw I) (X A : Type) [Fintype X] where
  kind : X → I
  kraft : ∑ x, ((2:ℝ)⁻¹)^(d.ask (kind x)) ≤ 1
  put : ∀ x, A → Fin (2 ^ d.reply (kind x))
  get : ∀ x, Fin (2 ^ d.reply (kind x)) → A

/-- Apply the Kraft bound to all strings whose total length fits the cap (sec:product). -/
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

/-- Per-message answer length (sec:product). -/
def len (x : Fin n → X) := ∑ k, d.reply (c.kind (x k))

/-- The overflow symbol and every possible padded question that fits (sec:product). -/
abbrev Packet (n q : ℕ) :=
  Option {x : Fin n → X // ∑ k, d.ask (c.kind (x k)) ≤ q}

/-- Count the actual question payloads before adjoining the overflow flag
of sec:scaleprice. This uses Kraft's inequality on all n slots. -/
theorem fits_card (n q : ℕ) :
    Fintype.card {x : Fin n → X // ∑ i, d.ask (c.kind (x i)) ≤ q} ≤ 2^q :=
  kraft_product (fun x => d.ask (c.kind x)) c.kraft n q

/-- The extra bit in the question budget suffices for the flag (sec:product). -/
theorem question_card (n q : ℕ) : Fintype.card (c.Packet n q) ≤ 2^(q+1) := by
  unfold Packet
  rw [Fintype.card_option, pow_succ]
  have h := c.fits_card n q
  have hp : 0 < (2:ℕ)^q := by positivity
  omega

/-- Concatenate the questions in order and set the flag on overflow (sec:product). -/
def send (q : ℕ) (x : Fin n → X) : c.Packet n q :=
  if h : ∑ k, d.ask (c.kind (x k)) ≤ q then some ⟨x,h⟩ else none

/-- The reply alphabets are allowed to depend on the questions (sec:product). -/
abbrev Replies (x : Fin n → X) := ∀ k, Fin (2 ^ d.reply (c.kind (x k)))

/-- Default visible answer tuple when the reply exceeds its cap (sec:product). -/
def blank (x : Fin n → X) : c.Replies x := fun _ => ⟨0,by positivity⟩

/-- The reply alphabet has one binary factor for each transmitted bit (sec:product). -/
theorem answer_card (x : Fin n → X) : Fintype.card (c.Replies x) = 2^c.len x := by
  unfold Replies
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, prod_pow_eq_pow_sum, len]

/-- Any enumeration into the fixed-width strings works, including padding the concatenated bits
with zeros. Decoding uses the same enumeration (sec:product). -/
def pack (x : Fin n → X) (h : c.len x ≤ a) : c.Replies x ↪ Fin (2^a) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [c.answer_card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) h))

/-- Encode a fitting visible tuple and send zero on overflow (sec:product). -/
def write (a : ℕ) (x : Fin n → X) (u : Fin n → A) : Fin (2^a) :=
  if h : c.len x ≤ a then c.pack x h (fun i => c.put (x i) (u i)) else ⟨0,by positivity⟩

/-- Decode a packet using the question-dependent reply alphabet and default tuple (sec:product). -/
def read (x : Fin n → X) (t : Fin (2^a)) : Fin n → A :=
  letI : Nonempty (c.Replies x) := ⟨c.blank x⟩
  let v := if h : c.len x ≤ a then Function.invFun (c.pack x h) t else c.blank x
  fun i => c.get (x i) (v i)

/-- Honest readback recovers all the individual visible answers (sec:product). -/
theorem read_write (x : Fin n → X) (h : c.len x ≤ a) (u : Fin n → A) :
    c.read x (c.write a x u) = fun k => c.get (x k) (c.put (x k) (u k)) := by
  letI : Nonempty (c.Replies x) := ⟨c.blank x⟩
  have he := Function.leftInverse_invFun (c.pack x h).injective (fun i => c.put (x i) (u i))
  simp only [read, write, dif_pos h, he]

#print axioms fits_card
#print axioms question_card
#print axioms answer_card
#print axioms read_write
end Codec
end MIPStar.GapFormal.Signal
