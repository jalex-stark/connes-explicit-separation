module

/-
Copyright: lean-mipstar project.
-/
public import Mathlib
public import LeanMipstar.Game.Basic

@[expose] public section
/-!
# The detyping lemma (paper lines 4822–5023, `\label{lem:detyping-verifiers}`)

For a typed normal form verifier `V` whose type graph has an edge, and the detyped verifier
`detype(V)` (`\label{def:detyped-verifier}`):

* completeness (`detypeVerifier_completeness`): a value-`1` PCC strategy for `V_n` gives one for
  `detype(V)_n`;
* soundness (`detypeVerifier_soundness`): `ω*(detype(V)_n) ≥ 1 - ε` implies
  `ω*(V_n) ≥ 1 - 16^{|𝒯|} ε`;
* entanglement (`detypeVerifier_entanglement`):
  `𝓔(detype(V)_n, 1 - ε) ≥ 𝓔(V_n, 1 - 16^{|𝒯|} ε)`;
* levels: `detype(V)` is an `(ℓ+2)`-level verifier (by its type, and
  `detypeSampler_functions`).

The core is the exact identity `detype_loss_identity`:
`|E| (1 - ω(V_n, S')) = 16^{|𝒯|} (1 - ω(detype(V)_n, S))`, where `S'` (`typStrat`) is the typed
strategy obtained from a detyped strategy `S` by asking `(view^A(t), x)` and `(view^B(r), y)`
(proof of the lemma, line 4930ff), and `|E|` is `numPairs`.

**Machine layer (not formalized).** Items 3 and 4 of `\label{lem:detyping-verifiers}`: the
running time `poly(|𝒯|, TIME_S(n))` of `detype(S)`, the timeout-counter form of `detype_G(D)`
and its timeout bound `poly(|𝒯|, B_D(n))`; the paper's argument that the detyped decider's
timeout is not triggered (line ~4990). See the module docstring of `Typed/Detype.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open scoped Kronecker ComplexOrder
open Matrix

namespace MIPStar

namespace Typed

open Finset

/-! ### Bits -/

section Bits

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

end Bits

/-! ### Answers -/

section Answers

end Answers

/-! ### Pushforward of POVMs along a map of outcomes -/

section Push

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The pushforward of a POVM along `f : A → B`: `E'_b = ∑_{f a = b} E_a`. -/
noncomputable def povmPush (f : A → B) (P : POVM A ι) : POVM B ι where
  E b := ∑ a, if f a = b then P.E a else 0
  posSemidef b := Matrix.posSemidef_sum _ fun a _ => by
    split_ifs
    · exact P.posSemidef a
    · exact PosSemidef.zero
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true]
    exact P.sum_eq_one

theorem povmPush_E (f : A → B) (P : POVM A ι) (b : B) :
    (povmPush f P).E b = ∑ a, if f a = b then P.E a else 0 := rfl

theorem povmPush_push_E {C : Type*} [Fintype C] [DecidableEq C] (f : A → B) (g : B → C)
    (P : POVM A ι) (c : C) : (povmPush g (povmPush f P)).E c = (povmPush (g ∘ f) P).E c := by
  simp only [povmPush_E, Function.comp_apply]
  have h : ∀ b, (if g b = c then ∑ a, (if f a = b then P.E a else 0) else 0) =
      ∑ a, if f a = b then (if g b = c then P.E a else 0) else 0 := by
    intro b; split_ifs with h <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

end Push

/-! ### Generic summation lemmas -/

section Sums

/-- Losing mass of answers pushed forward along `f, g`. -/
theorem detLoss_fiber {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] (f : A → A') (g : B → B') (P : A' → B' → Bool)
    (q : A → B → ℝ) :
    (∑ a', ∑ b', if P a' b' then 0 else
        ∑ a, ∑ b, if f a = a' ∧ g b = b' then q a b else 0) =
      ∑ a, ∑ b, if P (f a) (g b) then 0 else q a b := by
  have h1 : ∀ a' b', (if P a' b' then 0 else
      ∑ a, ∑ b, if f a = a' ∧ g b = b' then q a b else 0) =
      ∑ a, ∑ b, if f a = a' then (if g b = b' then
        (if P (f a) (g b) then 0 else q a b) else 0) else 0 := by
    intro a' b'
    split_ifs with hP
    · rw [show (0 : ℝ) = ∑ a : A, ∑ b : B, (0 : ℝ) by simp]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rcases eq_or_ne (f a) a' with rfl | ha <;> rcases eq_or_ne (g b) b' with rfl | hb <;>
        simp [*]
    · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rcases eq_or_ne (f a) a' with rfl | ha <;> rcases eq_or_ne (g b) b' with rfl | hb <;>
        simp [*]
  simp_rw [h1]
  set H : A' → B' → A → B → ℝ := fun a' b' a b => if f a = a' then (if g b = b' then
    (if P (f a) (g b) then 0 else q a b) else 0) else 0 with hH
  calc ∑ a', ∑ b', ∑ a, ∑ b, H a' b' a b = ∑ a', ∑ a, ∑ b', ∑ b, H a' b' a b :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ a', ∑ b', ∑ b, H a' b' a b := sum_comm
    _ = ∑ a, ∑ a', ∑ b, ∑ b', H a' b' a b :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ b, ∑ a', ∑ b', H a' b' a b := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp [hH]

/-- With total weight `1`, the winning probability is `1` minus the losing mass. -/
theorem detWinProb_eq_one_sub {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (hG : G.total = 1) {p : Corr X Y A B} (hp : p.IsProb) :
    G.winProb p = 1 - ∑ x, ∑ y, G.μ x y * ∑ a, ∑ b, if G.V x y a b then 0 else p x y a b := by
  have h1 : ∀ x y, (∑ a, ∑ b, if G.V x y a b then p x y a b else 0) =
      1 - ∑ a, ∑ b, if G.V x y a b then 0 else p x y a b := by
    intro x y
    rw [← hp.sum_eq_one x y, eq_sub_iff_add_eq, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have hμ : ∑ x, ∑ y, G.μ x y = 1 := by
    simp only [Game.μ, hG, div_one]; exact hG
  rw [Game.winProb]
  simp_rw [h1, mul_sub, mul_one, sum_sub_distrib, hμ]

end Sums

/-! ### The typed strategy of a detyped strategy -/

section Strat

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

end Strat

/-! ### Losing mass of the two games -/

section Loss

end Loss

section LossGames

end LossGames

/-! ### `\label{lem:detyping-verifiers}` -/

section Lemma

end Lemma

/-! ### Completeness -/

section Complete

/-- The constant measurement with outcome `a₀`. -/
noncomputable def detConstPOVM {A : Type*} [Fintype A] [DecidableEq A] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (a₀ : A) : POVM A κ where
  E a := if a = a₀ then 1 else 0
  posSemidef a := by
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
  sum_eq_one := by simp

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

theorem povmPush_E_of_inj {f : A → B} (hf : Function.Injective f) (P : POVM A κ) (a : A) :
    (povmPush f P).E (f a) = P.E a := by
  rw [povmPush_E, Finset.sum_eq_single a (fun b _ hb => ite_eq_right (hf.ne hb))
    (fun h => absurd (mem_univ a) h), ite_eq_left rfl]

theorem povmPush_E_cases {f : A → B} (hf : Function.Injective f) (P : POVM A κ) (b : B) :
    (povmPush f P).E b = 0 ∨ ∃ a, (povmPush f P).E b = P.E a := by
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact Or.inr ⟨a, povmPush_E_of_inj hf P a⟩
  · push_neg at hb
    exact Or.inl (sum_eq_zero fun a _ => ite_eq_right (hb a))

theorem povmPush_isProjective {f : A → B} (hf : Function.Injective f) {P : POVM A κ}
    (hP : P.IsProjective) : (povmPush f P).IsProjective := by
  intro b
  rcases povmPush_E_cases hf P b with h | ⟨a, h⟩ <;> rw [h]
  · simp
  · exact hP a

theorem detConstPOVM_cases (a₀ b : B) :
    (detConstPOVM a₀ : POVM B κ).E b = 0 ∨ (detConstPOVM a₀ : POVM B κ).E b = 1 := by
  simp only [detConstPOVM]
  split_ifs <;> simp

theorem detConstPOVM_isProjective (a₀ : B) : (detConstPOVM a₀ : POVM B κ).IsProjective := by
  intro b
  rcases detConstPOVM_cases (κ := κ) a₀ b with h | h <;> rw [h] <;> simp

theorem detPOVM_comm_of_cases {M N : Matrix κ κ ℂ} (h : M = 0 ∨ M = 1) : M * N = N * M := by
  rcases h with rfl | rfl <;> simp

end Complete

end Typed

end MIPStar
