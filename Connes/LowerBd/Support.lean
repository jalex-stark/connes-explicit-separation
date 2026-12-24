import Connes.Attain.Perfect
import Connes.Binary.Main
import Connes.LowerBd.Bits

/-!
# A lower bound counting only the question pairs that are asked

`total_size` counts all question pairs, including those of weight zero. Here only the pairs of
positive weight count: in a game of commuting value one and finite-dimensional value below one,
their number times the two numbers of answers is at least 72.

A question asked together with only one question of the other player can be removed: the answers
that it allows restrict the predicate at that other question. Once no such question is left,
every remaining question is in at least two asked pairs, and the bounds of `Bits` on the numbers
of questions apply to the questions that remain.

No such bound holds for the Shannon entropy of the question pair, which can be made arbitrarily
small by changing the positive weights (this remark is not formalized).
-/

namespace MIPStar.LowerBd

open scoped InnerProductSpace
open Finset
noncomputable section

section Asked
variable {X Y A B : Type} [Fintype A] [Fintype B]

/-- Some commuting-operator strategy never loses on the asked pairs `E`. -/
def Perf (E : X → Y → Prop) (V : X → Y → A → B → Prop) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (S : CoStrategy X Y A B H), ∀ x y a b, E x y → ¬ V x y a b → S.corr x y a b = 0

/-- Some deterministic strategy never loses on the asked pairs `E`. -/
def Sat (E : X → Y → Prop) (V : X → Y → A → B → Prop) : Prop :=
  ∃ (f : X → A) (g : Y → B), ∀ x y, E x y → V x y (f x) (g y)

lemma alice_marginal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy X Y A B H) (x : X) (y : Y) (b : B) :
    ∑ a, S.corr x y a b = sq (S.bob y b) S.ψ := by
  change ∑ a, sq (S.alice x a * S.bob y b) S.ψ = _
  rw [sq_sum, ← sum_mul, S.alice_sum, one_mul]

lemma Perf.swap {E : X → Y → Prop} {V : X → Y → A → B → Prop} (h : Perf E V) :
    Perf (fun y x => E x y) (fun y x b a => V x y a b) := by
  obtain ⟨H, _, _, _, S, h⟩ := h
  refine ⟨H, _, _, _, ⟨S.ψ, S.norm_ψ, S.bob, S.alice, S.bob_pos, S.alice_pos, S.bob_sum,
    S.alice_sum, fun y x b a => (S.comm x y a b).symm⟩, fun y x b a e v => ?_⟩
  rw [← h x y a b e v]
  have e := congrArg (fun T : H →L[ℂ] H => T S.ψ) (S.comm x y a b)
  change S.alice x a (S.bob y b S.ψ) = S.bob y b (S.alice x a S.ψ) at e
  rw [CoStrategy.corr, CoStrategy.corr]
  exact congrArg (fun z => (⟪S.ψ, z⟫_ℂ).re) e.symm

omit [Fintype A] [Fintype B] in
lemma Sat.swap {E : X → Y → Prop} {V : X → Y → A → B → Prop} (h : Sat E V) :
    Sat (fun y x => E x y) (fun y x b a => V x y a b) :=
  let ⟨f, g, h⟩ := h; ⟨g, f, fun y x => h x y⟩

lemma Perf.pull {X' Y' : Type} {E : X → Y → Prop} {V : X → Y → A → B → Prop} (h : Perf E V)
    (i : X' → X) (j : Y' → Y) :
    Perf (fun x y => E (i x) (j y)) (fun x y => V (i x) (j y)) := by
  obtain ⟨H, _, _, _, S, h⟩ := h
  exact ⟨H, _, _, _, ⟨S.ψ, S.norm_ψ, fun x => S.alice (i x), fun y => S.bob (j y),
    fun x => S.alice_pos (i x), fun y => S.bob_pos (j y), fun x => S.alice_sum (i x),
    fun y => S.bob_sum (j y), fun x y => S.comm (i x) (j y)⟩, fun x y => h (i x) (j y)⟩

variable [Fintype X] [Fintype Y]

/-- Remove a question of Alice that is asked with only one question of Bob. -/
lemma prune {E : X → Y → Prop} {V : X → Y → A → B → Prop} (h : Perf E V) (hs : ¬ Sat E V)
    {x₀ : X} {y₀ : Y} (h₀ : E x₀ y₀) (hu : ∀ y, E x₀ y → y = y₀) :
    Perf (fun x y => E x y ∧ x ≠ x₀)
      (fun x y a b => V x y a b ∧ (y = y₀ → ∃ a₀, V x₀ y₀ a₀ b)) ∧
    ¬ Sat (fun x y => E x y ∧ x ≠ x₀)
      (fun x y a b => V x y a b ∧ (y = y₀ → ∃ a₀, V x₀ y₀ a₀ b)) := by
  classical
  obtain ⟨H, _, _, _, S, h⟩ := h
  constructor
  · refine ⟨H, _, _, _, S, fun x y a b e v => ?_⟩
    by_cases hv : V x y a b
    · have hb : y = y₀ ∧ ∀ a₀, ¬ V x₀ y₀ a₀ b := by
        by_contra hn
        refine v ⟨hv, fun hy => ?_⟩
        by_contra! hc
        exact hn ⟨hy, hc⟩
      obtain ⟨rfl, hb⟩ := hb
      have hz : ∑ a, S.corr x y a b = 0 := by
        rw [alice_marginal, ← alice_marginal S x₀]
        exact sum_eq_zero fun a₀ _ => h x₀ y a₀ b h₀ (hb a₀)
      exact (sum_eq_zero_iff_of_nonneg fun a _ => S.corr_isProb.nonneg x y a b).mp hz a (mem_univ a)
    · exact h x y a b e.1 hv
  · rintro ⟨f, g, hw⟩
    have hp : ∃ a b, V x₀ y₀ a b := by
      by_contra! hn
      have := S.corr_isProb.sum_eq_one x₀ y₀
      rw [sum_eq_zero fun a _ => sum_eq_zero fun b _ => h x₀ y₀ a b h₀ (hn a b)] at this
      exact zero_ne_one this
    by_cases hx : ∃ x, E x y₀ ∧ x ≠ x₀
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨a₀, ha⟩ := (hw x y₀ hx).2 rfl
      refine hs ⟨Function.update f x₀ a₀, g, fun x y e => ?_⟩
      by_cases hx : x = x₀
      · subst hx; obtain rfl := hu y e; rwa [Function.update_self]
      · rw [Function.update_of_ne hx]; exact (hw x y ⟨e, hx⟩).1
    · obtain ⟨a₀, b₀, ha⟩ := hp
      refine hs ⟨Function.update f x₀ a₀, Function.update g y₀ b₀, fun x y e => ?_⟩
      by_cases hx' : x = x₀
      · subst hx'; obtain rfl := hu y e; rwa [Function.update_self, Function.update_self]
      · have hy : y ≠ y₀ := fun hy => hx ⟨x, hy ▸ e, hx'⟩
        rw [Function.update_of_ne hx', Function.update_of_ne hy]; exact (hw x y ⟨e, hx'⟩).1

open Classical in
/-- The number of asked pairs. -/
def pairs (E : X → Y → Prop) : ℕ := (univ.filter fun z : X × Y => E z.1 z.2).card

lemma pairs_swap (E : X → Y → Prop) : pairs (fun y x => E x y) = pairs E := by
  classical
  unfold pairs
  exact card_bij (fun z _ => z.swap) (by simp) (by simp [Prod.ext_iff]; tauto)
    (fun z hz => ⟨z.swap, by simpa using hz, rfl⟩)

lemma pairs_lt {E : X → Y → Prop} {x₀ : X} {y₀ : Y} (h₀ : E x₀ y₀) :
    pairs (fun x y => E x y ∧ x ≠ x₀) < pairs E := by
  classical
  unfold pairs
  refine card_lt_card ⟨fun z hz => ?_, fun hn => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1
  · have := hn (mem_filter.mpr ⟨mem_univ (x₀, y₀), h₀⟩)
    simp at this

/-- Every question that is asked at all is in at least two asked pairs. -/
def Core (E : X → Y → Prop) : Prop :=
  (∀ x y, E x y → ∃ z, z ≠ y ∧ E x z) ∧ ∀ x y, E x y → ∃ z, z ≠ x ∧ E z y

lemma exists_core (n : ℕ) : ∀ (E : X → Y → Prop) (V : X → Y → A → B → Prop), pairs E ≤ n →
    Perf E V → ¬ Sat E V → ∃ (F : X → Y → Prop) (U : X → Y → A → B → Prop),
      pairs F ≤ pairs E ∧ Core F ∧ Perf F U ∧ ¬ Sat F U := by
  induction n with
  | zero =>
    intro E V hn hp hs
    have he : ∀ x y, ¬ E x y := fun x y e => by have := pairs_lt e; omega
    exact ⟨E, V, le_rfl, ⟨fun x y e => (he x y e).elim, fun x y e => (he x y e).elim⟩, hp, hs⟩
  | succ n ih =>
    intro E V hn hp hs
    by_cases hc : Core E
    · exact ⟨E, V, le_rfl, hc, hp, hs⟩
    rcases not_and_or.mp hc with h | h
    · push_neg at h
      obtain ⟨x, y, e, hu⟩ := h
      have hu : ∀ z, E x z → z = y := fun z hz => by_contra fun hn => hu z hn hz
      obtain ⟨p, q⟩ := prune hp hs e hu
      have hl := pairs_lt e
      obtain ⟨F, U, hF, r⟩ := ih _ _ (by omega) p q
      exact ⟨F, U, by omega, r⟩
    · push_neg at h
      obtain ⟨x, y, e, hu⟩ := h
      have hu : ∀ z, E z y → z = x := fun z hz => by_contra fun hn => hu z hn hz
      obtain ⟨p, q⟩ := prune hp.swap (fun s => hs s.swap) e hu
      have hl : pairs (fun x' y' => E x' y' ∧ y' ≠ y) < pairs E := by
        rw [← pairs_swap E, ← pairs_swap fun x' y' => E x' y' ∧ y' ≠ y]
        exact pairs_lt (E := fun y x => E x y) e
      obtain ⟨F, U, hF, r⟩ := ih _ _ (by omega : pairs (fun x' y' => E x' y' ∧ y' ≠ y) ≤ n)
        p.swap (fun s => q s.swap)
      exact ⟨F, U, by omega, r⟩

lemma two_le_pairs {E : X → Y → Prop} (h : ∀ x, ∃ y z, z ≠ y ∧ E x y ∧ E x z) :
    2 * Fintype.card X ≤ pairs E := by
  classical
  unfold pairs
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _), mul_comm]
  refine card_nsmul_le_sum univ _ 2 fun x _ => ?_
  obtain ⟨y, z, hn, hy, hz⟩ := h x
  refine one_lt_card.mpr ⟨(x, y), by simpa using hy, (x, z), by simpa using hz, ?_⟩
  simpa using hn.symm

lemma pairs_pull {X' Y' : Type} [Fintype X'] [Fintype Y'] (E : X → Y → Prop) {i : X' → X}
    {j : Y' → Y} (hi : Function.Injective i) (hj : Function.Injective j) :
    pairs (fun x y => E (i x) (j y)) ≤ pairs E := by
  classical
  unfold pairs
  exact card_le_card_of_injOn (Prod.map i j) (fun z hz => by simpa using hz)
    ((hi.prodMap hj).injOn)

end Asked

/-- The game with weight one on the asked pairs. -/
def unitGame {X Y A B : Type} (E : X → Y → Prop) (V : X → Y → A → B → Prop) : Game X Y A B := by
  classical
  exact ⟨fun x y => if E x y then 1 else 0, fun x y => by dsimp only; split <;> norm_num,
    fun x y a b => decide (V x y a b)⟩

section Sizes

lemma Perf.answers {X Y A B : Type} [Fintype A] [Fintype B] {E : X → Y → Prop}
    {V : X → Y → A → B → Prop} (h : Perf E V) (x : X) : Nonempty A := by
  obtain ⟨H, _, _, _, S, _⟩ := h
  by_contra hn
  haveI := not_nonempty_iff.mp hn
  have h0 := congrArg (fun T : H →L[ℂ] H => T S.ψ) (S.alice_sum x)
  simp only [univ_eq_empty, sum_empty, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.one_apply] at h0
  have := S.norm_ψ
  rw [← h0, norm_zero] at this
  exact zero_ne_one this

lemma asked_of_not_sat {X Y A B : Type} [Fintype A] [Fintype B] {E : X → Y → Prop}
    {V : X → Y → A → B → Prop} (hp : Perf E V) (hs : ¬ Sat E V) : ∃ x y, E x y := by
  by_contra! hn
  choose f _ using fun x => exists_true_iff_nonempty.mpr (hp.answers x)
  choose g _ using fun y => exists_true_iff_nonempty.mpr (hp.swap.answers y)
  exact hs ⟨f, g, fun x y e => (hn x y e).elim⟩

section Unit
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {E : X → Y → Prop} {V : X → Y → A → B → Prop}

omit [Fintype A] [Fintype B] in
lemma unit_total (he : ∃ x y, E x y) : 1 ≤ (unitGame E V).total := by
  classical
  obtain ⟨x, y, e⟩ := he
  have h1 : (unitGame E V).w x y ≤ ∑ y, (unitGame E V).w x y :=
    single_le_sum (fun y _ => (unitGame E V).w_nonneg x y) (mem_univ y)
  have h2 : ∑ y, (unitGame E V).w x y ≤ (unitGame E V).total :=
    single_le_sum (f := fun x => ∑ y, (unitGame E V).w x y)
      (fun x _ => sum_nonneg fun y _ => (unitGame E V).w_nonneg x y) (mem_univ x)
  have h0 : (unitGame E V).w x y = 1 := if_pos e
  linarith

omit [Fintype A] [Fintype B] in
lemma unit_asked {x : X} {y : Y} (h : 0 < (unitGame E V).μ x y) : E x y := by
  classical
  by_contra hn
  have h0 : (unitGame E V).w x y = 0 := if_neg hn
  rw [Game.μ, h0, zero_div] at h
  exact lt_irrefl _ h

omit [Fintype A] [Fintype B] in
lemma unit_scale (he : ∃ x y, E x y) : Scale (unitGame E V) (unitGame E V).total := by
  classical
  refine ⟨unit_total he, fun x y h => ?_⟩
  have h0 : (unitGame E V).w x y = 1 := if_pos (unit_asked h)
  have ht := unit_total (V := V) he
  rw [Game.μ, h0, mul_one_div_cancel (by linarith)]

lemma unit_co (hp : Perf E V) (he : ∃ x y, E x y) : (unitGame E V).coValue = 1 := by
  classical
  have ht : (unitGame E V).total ≠ 0 := by have := unit_total (V := V) he; linarith
  obtain ⟨H, _, _, _, S, h⟩ := hp
  refine (Game.coValue_le_one _).antisymm (le_trans (le_of_eq ?_) (Game.le_coValue _ S))
  rw [← (unitGame E V).sum_μ ht, Game.winProb]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rcases ((unitGame E V).μ_nonneg x y).eq_or_lt with hz | hm
  · rw [← hz, zero_mul]
  · rw [show (∑ a, ∑ b, if (unitGame E V).V x y a b then S.corr x y a b else 0) = 1 from ?_, mul_one]
    rw [← S.corr_isProb.sum_eq_one x y]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hv : V x y a b
    · exact if_pos (decide_eq_true hv)
    · rw [h x y a b (unit_asked hm) hv, ite_self]

lemma unit_lose (hs : ¬ Sat E V) (he : ∃ x y, E x y) : ¬ Winner (unitGame E V) := by
  classical
  rintro ⟨f, g, hw⟩
  have ht := unit_total (V := V) he
  refine hs ⟨f, g, fun x y e => ?_⟩
  by_contra hv
  have hb : Bad (unitGame E V) x y (f x) (g y) := by
    refine ⟨?_, decide_eq_false hv⟩
    have h0 : (unitGame E V).w x y = 1 := if_pos e
    rw [Game.μ, h0]; positivity
  have hd := Game.detCorr_isProb f g
  have hc := hb.cover (unit_scale he) hd
  have hf := (single_le_sum (fun b _ => fee_nonneg (unit_scale he) hd x (f x) y b) (mem_univ (g y))).trans
    <| (single_le_sum (f := fun y => ∑ b, fee (unitGame E V) _ _ x (f x) y b)
      (fun y _ => sum_nonneg fun b _ => fee_nonneg (unit_scale he) hd x (f x) y b) (mem_univ y)).trans
    <| (single_le_sum (f := fun a => ∑ y, ∑ b, fee (unitGame E V) _ _ x a y b)
      (fun a _ => sum_nonneg fun y _ => sum_nonneg fun b _ => fee_nonneg (unit_scale he) hd x a y b)
      (mem_univ (f x))).trans
    <| (single_le_sum (f := fun x => ∑ a, ∑ y, ∑ b, fee (unitGame E V) _ _ x a y b)
      (fun x _ => sum_nonneg fun a _ => sum_nonneg fun y _ => sum_nonneg fun b _ =>
        fee_nonneg (unit_scale he) hd x a y b) (mem_univ x)).trans
      (fees_total (unit_scale he) hd)
  rw [hw, sub_self, mul_zero] at hf
  have h1 : Game.detCorr f g x y (f x) (g y) = 1 := by
    unfold Game.detCorr; exact if_pos ⟨rfl, rfl⟩
  linarith

end Unit

lemma side_sizes {m k : ℕ} {Y B : Type} [Fintype Y] [Fintype B] {E : Fin m → Y → Prop}
    {V : Fin m → Y → Fin k → B → Prop} (hp : Perf E V) (hs : ¬ Sat E V) :
    3 ≤ m ∧ 2 ≤ k ∧ (m ≤ 3 → 4 ≤ k) ∧ (k ≤ 2 → 6 ≤ m) := by
  have he := asked_of_not_sat hp hs
  have hc := unit_co hp he
  have hw := unit_scale (V := V) he
  have hl := unit_lose hs he
  have h1 : ¬ m ≤ 2 := fun h => hl (pair_winner hw hc h)
  have h2 : ¬ k ≤ 1 := fun h => hl (solo_winner hw hc h)
  have h3 : ¬ (m ≤ 5 ∧ k ≤ 2) := fun h => hl (five_winner_side hw hc h.1 h.2)
  have h4 : ¬ (m ≤ 3 ∧ k ≤ 3) := fun h => by
    obtain ⟨f, hf⟩ := cover_fin (Fin.pos_iff_nonempty.mpr (inhabited_of_perfect hc).1) h.1
    refine hl (perfect_of_uniform_loss ?_ hc (uniform_three hf hw (by simpa using h.2)))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_max_left _ _))) hw.one
  omega

/-- The bound for a relation of asked pairs. -/
theorem relation_size {X Y : Type} [Fintype X] [Fintype Y] {k l : ℕ} {E : X → Y → Prop}
    {V : X → Y → Fin k → Fin l → Prop} (hp : Perf E V) (hs : ¬ Sat E V)
    (hkl : 3 ≤ k ∨ 3 ≤ l) : 72 ≤ pairs E * k * l := by
  classical
  obtain ⟨F, U, hF, ⟨hx, hy⟩, hp, hs⟩ := exists_core _ E V le_rfl hp hs
  let P := {x // ∃ y, F x y}
  let Q := {y // ∃ x, F x y}
  let i : Fin (Fintype.card P) → X := fun u => ((Fintype.equivFin P).symm u).1
  let j : Fin (Fintype.card Q) → Y := fun v => ((Fintype.equivFin Q).symm v).1
  have hi : Function.Injective i := Subtype.val_injective.comp (Equiv.injective _)
  have hj : Function.Injective j := Subtype.val_injective.comp (Equiv.injective _)
  have si {x y} (h : F x y) : ∃ u, i u = x := ⟨Fintype.equivFin P ⟨x, y, h⟩, by simp [i]⟩
  have sj {x y} (h : F x y) : ∃ v, j v = y := ⟨Fintype.equivFin Q ⟨y, x, h⟩, by simp [j]⟩
  have hp' := hp.pull i j
  have hs' : ¬ Sat (fun x y => F (i x) (j y)) (fun x y => U (i x) (j y)) := by
    rintro ⟨f, g, h⟩
    choose a _ using fun x => exists_true_iff_nonempty.mpr (hp.answers x)
    choose b _ using fun y => exists_true_iff_nonempty.mpr (hp.swap.answers y)
    refine hs ⟨Function.extend i f a, Function.extend j g b, fun x y e => ?_⟩
    obtain ⟨u, rfl⟩ := si e
    obtain ⟨v, rfl⟩ := sj e
    rw [hi.extend_apply, hj.extend_apply]
    exact h u v e
  have dx := two_le_pairs (E := fun x y => F (i x) (j y)) fun u => by
    obtain ⟨y, h⟩ := ((Fintype.equivFin P).symm u).2
    obtain ⟨z, hn, hz⟩ := hx _ _ h
    obtain ⟨v, rfl⟩ := sj h
    obtain ⟨w, rfl⟩ := sj hz
    exact ⟨v, w, fun e => hn (e ▸ rfl), h, hz⟩
  have dy := two_le_pairs (E := fun y x => F (i x) (j y)) fun v => by
    obtain ⟨x, h⟩ := ((Fintype.equivFin Q).symm v).2
    obtain ⟨z, hn, hz⟩ := hy _ _ h
    obtain ⟨u, rfl⟩ := si h
    obtain ⟨w, rfl⟩ := si hz
    exact ⟨u, w, fun e => hn (e ▸ rfl), h, hz⟩
  rw [pairs_swap fun x y => F (i x) (j y)] at dy
  have hle := (pairs_pull F hi hj).trans hF
  obtain ⟨a1, a2, a3, a4⟩ := side_sizes hp' hs'
  obtain ⟨b1, b2, b3, b4⟩ := side_sizes hp'.swap fun s => hs' s.swap
  rw [Fintype.card_fin] at dx dy
  have key : (12 ≤ pairs E ∧ 2 * 3 ≤ k * l) ∨ (12 ≤ pairs E ∧ 3 * 2 ≤ k * l) ∨
      (8 ≤ pairs E ∧ 3 * 3 ≤ k * l) ∨ (6 ≤ pairs E ∧ 4 * 4 ≤ k * l) := by
    by_cases c1 : k ≤ 2
    · exact .inl ⟨by have := a4 c1; omega, Nat.mul_le_mul a2 (by omega)⟩
    by_cases c2 : l ≤ 2
    · exact .inr (.inl ⟨by have := b4 c2; omega, Nat.mul_le_mul (by omega) b2⟩)
    by_cases c3 : k ≤ 3 ∨ l ≤ 3
    · exact .inr (.inr (.inl ⟨by omega, Nat.mul_le_mul (by omega) (by omega)⟩))
    · exact .inr (.inr (.inr ⟨by omega, Nat.mul_le_mul (by omega) (by omega)⟩))
  rw [mul_assoc]
  rcases key with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    exact le_trans (by norm_num) (Nat.mul_le_mul h h')

end Sizes

/-- The number of question pairs of positive weight. -/
def asked (C : CGame) : ℕ :=
  pairs fun (x : Fin C.nX) (y : Fin C.nY) => 0 < C.weight x y

/-- In a perfect separation, the number of question pairs of positive weight times the numbers
of answers is at least 72. -/
theorem support_size (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    72 ≤ asked C * C.nA * C.nB := by
  have ht : C.toGame.total ≠ 0 := positive_total hc
  have hm {x : Fin C.nX} {y : Fin C.nY} (h : 0 < C.weight x y) : 0 < C.toGame.μ x y :=
    div_pos (by rw [CGame.toGame_w]; exact_mod_cast h)
      (lt_of_le_of_ne (sum_nonneg fun x _ => sum_nonneg fun y _ => C.toGame.w_nonneg x y) ht.symm)
  refine relation_size (V := fun x y a b => C.toGame.V x y a b = true) ?_ ?_
    (Connes.Binary.necessary C hc hq).2.2.2.2
  · obtain ⟨H, _, _, _, S, hS⟩ := Connes.Attain.perfect_realization_cgame C hc
    refine ⟨H, _, _, _, S, fun x y a b e hv => ?_⟩
    have hw := game_scale C
    have hd := S.corr_isProb
    have hb : Bad C.toGame x y a b := ⟨hm e, Bool.eq_false_iff.mpr hv⟩
    have hf := fees_total hw hd
    rw [hS, sub_self, mul_zero] at hf
    have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun a _ => sum_nonneg fun y _ =>
      sum_nonneg fun b _ => fee_nonneg hw hd x a y b).mp (hf.antisymm (sum_nonneg fun x _ =>
        sum_nonneg fun a _ => sum_nonneg fun y _ => sum_nonneg fun b _ =>
          fee_nonneg hw hd x a y b)) x (mem_univ x)
    have h3 := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun y _ =>
      sum_nonneg fun b _ => fee_nonneg hw hd x a y b).mp h4 a (mem_univ a)
    have h2 := (sum_eq_zero_iff_of_nonneg fun y _ =>
      sum_nonneg fun b _ => fee_nonneg hw hd x a y b).mp h3 y (mem_univ y)
    have h1 := (sum_eq_zero_iff_of_nonneg fun b _ => fee_nonneg hw hd x a y b).mp h2 b (mem_univ b)
    exact ((hb.cover hw hd).trans h1.le).antisymm (hd.nonneg x y a b)
  · rintro ⟨f, g, h⟩
    refine hq.ne (winner_of_safe ht f g fun x y hb => ?_).values.2
    have hp : 0 < C.weight x y := by
      by_contra hn
      have h0 : C.toGame.w x y = 0 := by rw [CGame.toGame_w]; exact_mod_cast Nat.eq_zero_of_not_pos hn
      have := hb.1
      rw [Game.μ, h0, zero_div] at this
      exact lt_irrefl _ this
    exact Bool.eq_false_iff.mp hb.2 (h x y hp)

/-- `support_size` in bits. -/
theorem support_bits (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    Real.logb 2 72 ≤ Real.logb 2 (asked C) + Real.logb 2 C.nA + Real.logb 2 C.nB := by
  have h := support_size C hc hq
  have ha : asked C ≠ 0 := fun h0 => by rw [h0] at h; omega
  obtain ⟨_, _, hA, hB⟩ := basic_sizes C hc hq
  rw [← Real.logb_mul (by positivity) (by positivity), ← Real.logb_mul (by positivity) (by positivity)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h)

end
end MIPStar.LowerBd
