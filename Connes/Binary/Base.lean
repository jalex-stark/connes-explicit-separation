module

public import LeanMipstar.Game.Basic

@[expose] public section
/-! Supported losing outcomes and a common scale for quantitative game bounds.
The game need not have any questions, any answers, or any weight. -/
namespace MIPStar.Connes.Binary

noncomputable section

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {p : Corr X Y A B} {W : ℝ}

/-- A deterministic strategy attaining score one. -/
def Perfect (G : Game X Y A B) : Prop :=
  ∃ (f : X → A) (g : Y → B), G.winProb (Game.detCorr f g) = 1

/-- A forbidden outcome has a genuine positive chance of being tested. -/
def Forbidden (G : Game X Y A B) (x : X) (y : Y) (a : A) (b : B) : Prop :=
  0 < G.μ x y ∧ G.V x y a b = false

/-- The joint probability of testing and losing at a given outcome. -/
def charge (G : Game X Y A B) (p : Corr X Y A B) (x : X) (y : Y) (a : A) (b : B) :=
  G.μ x y * (if G.V x y a b then 0 else p x y a b)

/-- Reciprocal lower bound on every positive question weight after normalization. -/
structure Budget (G : Game X Y A B) (W : ℝ) : Prop where
  one : 1 ≤ W
  scale : ∀ x y, 0 < G.μ x y → 1 ≤ W * G.μ x y

omit [Fintype A] [Fintype B] in
theorem Budget.pos (h : Budget G W) : 0 < W := zero_lt_one.trans_le h.one

/-- Convenient choice for an integer-weighted game, including weight zero. -/
def weight (C : CGame) := max (1 : ℝ) C.toGame.total

theorem budget (C : CGame) : Budget C.toGame (weight C) := by
  refine ⟨le_max_left _ _, ?_⟩
  intro x y h
  have ht : C.toGame.total ≠ 0 := by
    intro h0
    simp [Game.μ,h0] at h
  have hp : 0 < C.toGame.w x y := by
    by_contra! h0
    have z := le_antisymm h0 (C.toGame.w_nonneg x y)
    rw [Game.μ,z,zero_div] at h
    exact lt_irrefl _ h
  have hw : 1 ≤ C.toGame.w x y := by
    rw [CGame.toGame_w] at hp ⊢
    exact_mod_cast (show 1 ≤ C.weight x y from (by exact_mod_cast hp : 0 < C.weight x y))
  calc
    1 ≤ C.toGame.w x y := hw
    _ = C.toGame.total * C.toGame.μ x y := by rw [Game.μ]; field_simp
    _ ≤ weight C * C.toGame.μ x y :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) h.le

/-- A perfect deterministic strategy also attains both operator values. -/
theorem Perfect.values (h : Perfect G) : G.cValue = 1 ∧ G.qValue = 1 ∧ G.coValue = 1 := by
  obtain ⟨f,g,t⟩ := h
  have h₁ : 1 ≤ G.cValue := t ▸ G.le_cValue f g
  have h₂ := h₁.trans G.cValue_le_qValue
  have h₃ := h₂.trans G.qValue_le_coValue
  exact ⟨le_antisymm G.cValue_le_one h₁, le_antisymm G.qValue_le_one h₂,
    le_antisymm G.coValue_le_one h₃⟩

/-- Avoiding all forbidden tuples is enough as long as some question is tested. -/
theorem perfect_of_avoids (ht : G.total ≠ 0) (f : X → A) (g : Y → B)
    (h : ∀ x y, ¬ Forbidden G x y (f x) (g y)) : Perfect G := by
  refine ⟨f,g,?_⟩
  rw [G.winProb_detCorr]
  refine Eq.trans ?_ (G.sum_μ ht)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rcases (G.μ_nonneg x y).eq_or_lt with hz | hp
  · rw [← hz,zero_mul]
  · have hv : G.V x y (f x) (g y) = true := by
      cases e : G.V x y (f x) (g y) with
      | true => rfl
      | false => exact (h x y ⟨hp,e⟩).elim
    simp only [hv,ite_true,mul_one]

theorem co_zero (ht : G.total = 0) : G.coValue = 0 := by
  refine le_antisymm (G.coValue_le le_rfl ?_) G.coValue_nonneg
  intro H _ _ _ S
  simp [Game.winProb,Game.μ,ht]

theorem charge_nonneg (G : Game X Y A B) (hp : p.IsProb) (x y a b) :
    0 ≤ charge G p x y a b := by
  refine mul_nonneg (G.μ_nonneg x y) ?_
  split
  · exact le_rfl
  · exact hp.nonneg x y a b

theorem Forbidden.le_charge {x y a b} (h : Forbidden G x y a b)
    (w : Budget G W) (hp : p.IsProb) : p x y a b ≤ W * charge G p x y a b := by
  rw [charge,h.2,ite_eq_right (by decide : ¬ false = true),← mul_assoc]
  exact le_mul_of_one_le_left (hp.nonneg x y a b) (w.scale x y h.1)

/-- The charges sum to at most the loss in the trusted score normalization. -/
theorem charges (G : Game X Y A B) (hp : p.IsProb) :
    ∑ x, ∑ y, ∑ a, ∑ b, charge G p x y a b ≤ 1 - G.winProb p := by
  rw [le_sub_iff_add_le, Game.winProb, ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum ?_) G.sum_μ_le_one
  intro x _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [charge,← Finset.mul_sum,← mul_add,← Finset.sum_add_distrib]
  have h (a b) : (if G.V x y a b then 0 else p x y a b) +
      (if G.V x y a b then p x y a b else 0) = p x y a b := by
    split <;> simp
  simp only [h,hp.sum_eq_one,mul_one,le_refl]

/-- A single outcome is bounded by its sum with all other outcomes. -/
theorem single_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → κ → ℝ}
    (h : ∀ i j, 0 ≤ f i j) (i j) : f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => h i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h i j)
      (Finset.mem_univ i))

theorem charge_le (G : Game X Y A B) (hp : p.IsProb) (x y a b) :
    charge G p x y a b ≤ 1 - G.winProb p := by
  apply le_trans (single_sum (charge_nonneg G hp x y) a b)
  apply le_trans _ (charges G hp)
  exact single_sum (fun x y => Finset.sum_nonneg fun a _ => Finset.sum_nonneg
    fun b _ => charge_nonneg G hp x y a b) x y

theorem margin_nonneg {K : ℝ} (hK : 1 ≤ K) : 0 ≤ 1 - 1/K :=
  sub_nonneg.mpr (div_le_self zero_le_one hK)

theorem margin_mono {K L : ℝ} (hK : 0 < K) (h : K ≤ L) :
    1 - 1/K ≤ 1 - 1/L := sub_le_sub_left (one_div_le_one_div_of_le hK h) _

theorem margin {K s : ℝ} (hK : 0 < K) (h : 1 ≤ K * (1-s)) : s ≤ 1 - 1/K := by
  rw [le_sub_comm, div_le_iff₀ hK, mul_comm]
  exact h

/-- Passing from a uniform loss estimate to a supremum needs no attaining strategy. -/
theorem co_margin {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (S : CoStrategy X Y A B H), 1 ≤ K * (1 - G.winProb S.corr)) :
    G.coValue ≤ 1 - 1/K := by
  apply G.coValue_le (margin_nonneg hK)
  intro H _ _ _ S
  exact margin (zero_lt_one.trans_le hK) (h H S)

/-- A nonperfect deterministic strategy must lose at least the smallest atom. -/
theorem classical_gap (w : Budget G W) (h : ¬ Perfect G) : G.cValue ≤ 1 - 1/W := by
  by_cases ht : G.total = 0
  · have hz := co_zero ht
    exact (G.cValue_le_qValue.trans G.qValue_le_coValue).trans
      (hz.le.trans (margin_nonneg w.one))
  refine G.cValue_le (margin_nonneg w.one) ?_
  intro f g
  have bad : ∃ x y, Forbidden G x y (f x) (g y) := by
    by_contra! ha
    exact h (perfect_of_avoids ht f g ha)
  obtain ⟨x,y,q⟩ := bad
  have hp := Game.detCorr_isProb f g
  apply margin w.pos
  have hq := q.le_charge w hp
  rw [show Game.detCorr f g x y (f x) (g y) = 1 by simp [Game.detCorr]] at hq
  exact hq.trans (mul_le_mul_of_nonneg_left (charge_le G hp x y _ _) w.pos.le)

#print axioms budget
#print axioms charges
#print axioms classical_gap

end
end MIPStar.Connes.Binary
