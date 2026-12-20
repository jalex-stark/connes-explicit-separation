import Connes.LowerBd.Cover

/-!
# Weighted games and row restrictions

Basic score and transpose arguments follow the conventions of
Connes/Binary/{Base,Swap}.lean.
This file imports only our lower-bound modules and the trusted game API.
-/

namespace MIPStar.LowerBd
noncomputable section
open Finset

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B} {W : ℝ} {p : Corr X Y A B}

/-- An actual deterministic winner for the trusted normalized score. -/
def Winner (G : Game X Y A B) : Prop :=
  ∃ (f : X → A) (g : Y → B), G.winProb (Game.detCorr f g) = 1

theorem Winner.values (h : Winner G) : G.cValue = 1 ∧ G.qValue = 1 := by
  obtain ⟨f, g, h⟩ := h
  have hc := h.ge.trans (G.le_cValue f g)
  exact ⟨G.cValue_le_one.antisymm hc, G.qValue_le_one.antisymm (hc.trans G.cValue_le_qValue)⟩

/-- Losing tuples at pairs actually tested by the referee. -/
def Bad (G : Game X Y A B) (x : X) (y : Y) (a : A) (b : B) : Prop :=
  0 < G.μ x y ∧ G.V x y a b = false

theorem winner_of_safe (ht : G.total ≠ 0) (f : X → A) (g : Y → B)
    (h : ∀ x y, ¬ Bad G x y (f x) (g y)) : Winner G := by
  refine ⟨f, g, ?_⟩
  rw [G.winProb_detCorr]
  apply Eq.trans _ (G.sum_μ ht)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rcases (G.μ_nonneg x y).eq_or_lt with hz | hp
  · simp only [← hz, zero_mul]
  · have hv := Bool.eq_true_of_not_eq_false fun e => h x y ⟨hp, e⟩
    simp only [hv, ite_true, mul_one]

theorem no_weight (ht : G.total = 0) : G.coValue = 0 := by
  apply le_antisymm _ G.coValue_nonneg
  refine G.coValue_le le_rfl fun _ _ _ _ _ => ?_
  simp [Game.winProb, Game.μ, ht]

theorem positive_total (h : G.coValue = 1) : G.total ≠ 0 :=
  fun ht => zero_ne_one ((no_weight ht).symm.trans h)

/-- Reciprocal lower bound on positive question probabilities. -/
structure Scale (G : Game X Y A B) (W : ℝ) : Prop where
  one : 1 ≤ W
  weight : ∀ x y, 0 < G.μ x y → 1 ≤ W * G.μ x y

omit [Fintype A] [Fintype B] in
theorem Scale.pos (hw : Scale G W) : 0 < W := zero_lt_one.trans_le hw.one

/-- An explicit scale for natural weights, ignoring indices outside the alphabets. -/
def scale (C : CGame) : ℝ := max 1 C.toGame.total

theorem game_scale (C : CGame) : Scale C.toGame (scale C) := by
  refine ⟨le_max_left _ _, ?_⟩
  intro x y h
  have ht : C.toGame.total ≠ 0 := by
    intro he
    simp [Game.μ, he] at h
  have hp : 0 < C.toGame.w x y := by
    apply lt_of_le_of_ne (C.toGame.w_nonneg x y)
    intro he
    rw [Game.μ, ← he, zero_div] at h
    exact lt_irrefl _ h
  have hn : 1 ≤ C.toGame.w x y := by
    rw [CGame.toGame_w] at hp ⊢
    have hn : 1 ≤ C.weight x y := by exact_mod_cast hp
    exact_mod_cast hn
  have he : C.toGame.w x y = C.toGame.total * C.toGame.μ x y := by
    rw [Game.μ]
    field_simp
  exact (hn.trans_eq he).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h.le)

/-- Loss at a single tuple, scaled up so that it covers its unweighted probability. -/
def fee (G : Game X Y A B) (W : ℝ) (p : Corr X Y A B) (x : X) (a : A) (y : Y) (b : B) : ℝ :=
  W * (G.μ x y * (if G.V x y a b then 0 else p x y a b))

omit [Fintype A] [Fintype B] in
theorem fee_eq {x y a b} (hv : G.V x y a b = false) :
    fee G W p x a y b = W * G.μ x y * p x y a b := by
  simp only [fee, hv, Bool.false_eq_true, ↓reduceIte, mul_assoc]

theorem fee_nonneg (hw : Scale G W) (hp : p.IsProb) (x a y b) :
    0 ≤ fee G W p x a y b := by
  apply mul_nonneg hw.pos.le
  apply mul_nonneg (G.μ_nonneg x y)
  split
  · exact le_rfl
  · exact hp.nonneg x y a b

theorem Bad.cover {x y a b} (h : Bad G x y a b) (hw : Scale G W) (hp : p.IsProb) :
    p x y a b ≤ fee G W p x a y b := by
  rw [fee_eq h.2]
  exact le_mul_of_one_le_left (hp.nonneg x y a b) (hw.weight x y h.1)

theorem fees_total (hw : Scale G W) (hp : p.IsProb) :
    ∑ x, ∑ a, ∑ y, ∑ b, fee G W p x a y b ≤ W * (1 - G.winProb p) := by
  simp only [fee, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hw.pos.le
  rw [le_sub_iff_add_le, Game.winProb, ← sum_add_distrib]
  apply le_trans _ G.sum_μ_le_one
  apply sum_le_sum
  intro x _
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have he (a b) : (if G.V x y a b then 0 else p x y a b) +
      (if G.V x y a b then p x y a b else 0) = p x y a b := by
    split <;> simp only [zero_add, add_zero]
  simp only [← mul_sum, ← mul_add, ← sum_add_distrib, he, hp.sum_eq_one, mul_one, le_refl]

theorem row_fees (hw : Scale G W) (hp : p.IsProb) (x : X) :
    ∑ a, ∑ y, ∑ b, fee G W p x a y b ≤ W * (1 - G.winProb p) := by
  apply le_trans _ (fees_total hw hp)
  exact single_le_sum (fun x _ => sum_nonneg fun a _ => sum_nonneg fun y _ =>
    sum_nonneg fun b _ => fee_nonneg hw hp x a y b) (mem_univ x)

/-- Exchanging the parties preserves the question distribution. -/
def flip (G : Game X Y A B) : Game Y X B A where
  w y x := G.w x y
  w_nonneg y x := G.w_nonneg x y
  V y x b a := G.V x y a b

omit [Fintype A] [Fintype B] in
theorem flip_μ (G : Game X Y A B) (x y) : (flip G).μ y x = G.μ x y := by
  have ht : (flip G).total = G.total := by
    unfold Game.total
    rw [sum_comm]
    rfl
  rw [Game.μ, ht]
  rfl

omit [Fintype A] [Fintype B] in
theorem Scale.flip (hw : Scale G W) : Scale (LowerBd.flip G) W := by
  refine ⟨hw.one, ?_⟩
  intro y x
  rw [flip_μ]
  exact hw.weight x y

theorem flip_det (G : Game X Y A B) (f : X → A) (g : Y → B) :
    (flip G).winProb (Game.detCorr g f) = G.winProb (Game.detCorr f g) := by
  rw [Game.winProb_detCorr, Game.winProb_detCorr, sum_comm]
  simp only [flip_μ]
  rfl

theorem Winner.back (h : Winner (flip G)) : Winner G := by
  obtain ⟨g, f, h⟩ := h
  exact ⟨f, g, (flip_det G f g).symm.trans h⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : CoStrategy X Y A B H)

/-- Exchange the POVMs on the same Hilbert space. -/
def reverse : CoStrategy Y X B A H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice := S.bob
  bob := S.alice
  alice_pos := S.bob_pos
  bob_pos := S.alice_pos
  alice_sum := S.bob_sum
  bob_sum := S.alice_sum
  comm y x b a := (S.comm x y a b).symm

omit [Fintype X] [Fintype Y] in
theorem reverse_corr (x y a b) : (reverse S).corr y x b a = S.corr x y a b := by
  have e := congrArg (fun T : H →L[ℂ] H => T S.ψ) (S.comm x y a b)
  change S.alice x a (S.bob y b S.ψ) = S.bob y b (S.alice x a S.ψ) at e
  rw [CoStrategy.corr, CoStrategy.corr, e]
  rfl

theorem flip_score (G : Game X Y A B) :
    (flip G).winProb (reverse S).corr = G.winProb S.corr := by
  rw [Game.winProb, Game.winProb, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [flip_μ, sum_comm]
  simp only [reverse_corr]
  rfl

theorem flip_le (G : Game X Y A B) : G.coValue ≤ (flip G).coValue := by
  apply G.coValue_le (flip G).coValue_nonneg
  intro H _ _ _ S
  rw [← flip_score S]
  exact Game.le_coValue _ _

theorem flip_one (h : G.coValue = 1) : (flip G).coValue = 1 :=
  (flip G).coValue_le_one.antisymm (h.ge.trans (flip_le G))

/-- Bob's measurement as a row. -/
def bob (y : Y) : Row B H := ⟨S.bob y, S.bob_pos y, S.bob_sum y⟩

/-- Alice's measurement as a row. -/
def alice (x : X) : Row A H := ⟨S.alice x, S.alice_pos x, S.alice_sum x⟩

omit [Fintype X] [Fintype Y] in
theorem unit_sq : sq 1 S.ψ = 1 := by rw [sq_id, S.norm_ψ, one_pow]

/-- Uniform loss passes to the supremum, including when there are no strategies. -/
theorem uniform_loss {M : ℝ} (hM : 1 ≤ M)
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (S : CoStrategy X Y A B H), 1 ≤ M * (1 - G.winProb S.corr)) :
    G.coValue ≤ 1 - 1/M := by
  refine G.coValue_le (sub_nonneg.mpr (div_le_self zero_le_one hM)) ?_
  intro H _ _ _ T
  rw [le_sub_comm, div_le_iff₀ (zero_lt_one.trans_le hM), mul_comm]
  exact h H T

theorem perfect_of_uniform_loss {M : ℝ} (hM : 1 ≤ M) (hc : G.coValue = 1)
    (h : Winner G ∨ G.coValue ≤ 1 - 1/M) : Winner G := by
  refine h.resolve_right ?_
  rw [hc]
  exact not_le.mpr (sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans_le hM)))

end
end MIPStar.LowerBd
