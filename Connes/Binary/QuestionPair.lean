module

public import Connes.Binary.Effects
public import Connes.Binary.Incidence
public import Connes.Binary.Singleton

@[expose] public section
/-! Two questions for one prover suffice to bound the commuting value
away from one whenever there is no perfect deterministic strategy. -/
namespace MIPStar.Connes.Binary

open scoped InnerProductSpace
noncomputable section

/-- Answer count with a positive floor, including the empty case. -/
def width (n : ℕ) : ℝ := max 1 n

theorem width_one (n : ℕ) : 1 ≤ width n := le_max_left _ _
theorem width_pos (n : ℕ) : 0 < width n := zero_lt_one.trans_le (width_one n)

variable {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]
    {G : Game (Fin 2) Y A B} {W : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For any proposed pair of Alice answers, some Bob question must
rule out all replies, or else Bob can choose a compatible reply everywhere. -/
theorem blocked (ht : G.total ≠ 0) (hn : ¬ Perfect G) (a c : A) :
    ∃ y, ∀ b, Forbidden G 0 y a b ∨ Forbidden G 1 y c b := by
  by_contra! h
  choose g hg using h
  refine hn (perfect_of_avoids ht ![a,c] g ?_)
  intro x y
  fin_cases x
  · exact (hg y).1
  · exact (hg y).2

/-- Use the larger coefficient on a forbidden outcome, separately at each b. -/
theorem blocked_term (w : Budget G W) (S : CoStrategy (Fin 2) Y A B H)
    (a c : A) (y : Y) (b : B) (t : ℝ)
    (h : Forbidden G 0 y a b ∨ Forbidden G 1 y c b) :
    2*t*(⟪S.alice 0 a S.ψ,S.bob y b (S.alice 1 c S.ψ)⟫_ℂ).re ≤
    t^2 * W * (charge G S.corr 0 y a b + charge G S.corr 1 y c b) +
      (S.corr 0 y a b + S.corr 1 y c b) := by
  have hp := S.corr_isProb
  have ht := sq_nonneg t
  have hm := mul_nonneg ht w.pos.le
  rcases h with h | h
  · apply (mixed S 0 1 y a c b t).trans
    linarith only [mul_le_mul_of_nonneg_left (h.le_charge w hp) ht,
      mul_nonneg hm (charge_nonneg G hp 1 y c b),hp.nonneg 0 y a b]
  · rw [re_map_symm (S.bob_pos y b)]
    apply (mixed S 1 0 y c a b t).trans
    linarith only [mul_le_mul_of_nonneg_left (h.le_charge w hp) ht,
      mul_nonneg hm (charge_nonneg G hp 0 y a b),hp.nonneg 1 y c b]

/-- A missing compatible reply bounds the Alice overlap by two marginal
probabilities and the sum of the incident losses. -/
theorem blocked_overlap (w : Budget G W) (ht : G.total ≠ 0) (hn : ¬ Perfect G)
    (S : CoStrategy (Fin 2) Y A B H) (a c : A) (t : ℝ) :
    2*t*(⟪S.alice 0 a S.ψ,S.alice 1 c S.ψ⟫_ℂ).re ≤
    t^2 * W * (incident G S.corr 0 a + incident G S.corr 1 c) +
      (mass S 0 a + mass S 1 c) := by
  obtain ⟨y,hy⟩ := blocked ht hn a c
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => blocked_term w S a c y b t (hy b))
  rw [← Finset.mul_sum, ← Complex.re_sum, ← inner_sum, ← _root_.sum_apply,
    S.bob_sum] at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, corr_sum, corr_sum] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (incident_row G S.corr_isProb 0 y a) (incident_row G S.corr_isProb 1 y c))
      (mul_nonneg (sq_nonneg t) w.pos.le)) le_rfl)

omit [Fintype Y] in
theorem pair_overlaps (S : CoStrategy (Fin 2) Y A B H) :
    ∑ a, ∑ c, (⟪S.alice 0 a S.ψ,S.alice 1 c S.ψ⟫_ℂ).re = 1 := by
  simp only [← Complex.re_sum, ← inner_sum, ← sum_inner, sum_alice,
    inner_self_eq_norm_sq_to_K, S.norm_ψ]
  simp

/-- The coefficient t will be chosen equal to twice the answer count. -/
theorem pair_estimate (w : Budget G W) (ht : G.total ≠ 0) (hn : ¬ Perfect G)
    (S : CoStrategy (Fin 2) Y A B H) (t : ℝ) :
    2*t ≤ t^2 * W * (width (Fintype.card A) * (1 - G.winProb S.corr)) +
      width (Fintype.card A) * (1+1) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun c _ => blocked_overlap w ht hn S a c t
  simp only [← Finset.mul_sum,pair_overlaps,mul_one,Finset.sum_add_distrib] at h
  have hn' : (Fintype.card A : ℝ) ≤ width (Fintype.card A) := le_max_right _ _
  have hd := incident_total G S.corr_isProb
  rw [Fin.sum_univ_two] at hd
  have hd' : 0 ≤ (∑ a, incident G S.corr 0 a) + (∑ a, incident G S.corr 1 a) :=
    add_nonneg (Finset.sum_nonneg fun a _ => incident_nonneg G S.corr_isProb 0 a)
      (Finset.sum_nonneg fun a _ => incident_nonneg G S.corr_isProb 1 a)
  have hu := mul_le_mul hn' hd hd' (width_pos _).le
  have hv := mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg t) w.pos.le)
  have hw := mul_le_mul_of_nonneg_right hn' (show (0:ℝ) ≤ 1+1 by norm_num)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    mass_sum,← mul_add] at h
  exact h.trans (add_le_add hv hw)

theorem pair_multiplier (n : ℕ) : 1 ≤ 2 * width n ^ 2 :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (width_one n))

/-- With just two Alice questions, either a deterministic strategy wins
perfectly or the score of every commuting strategy misses one by at
least the smallest question weight divided by twice the squared width. -/
theorem pair_gap (w : Budget G W) :
    Perfect G ∨ G.coValue ≤ 1 - 1 / (2 * width (Fintype.card A) ^ 2 * W) := by
  by_cases hn : Perfect G
  · exact .inl hn
  right
  have hK := one_le_mul_of_one_le_of_one_le (pair_multiplier (Fintype.card A)) w.one
  by_cases ht : G.total = 0
  · rw [co_zero ht]
    exact margin_nonneg hK
  apply co_margin hK
  intro H _ _ _ S
  let m := width (Fintype.card A)
  have hm : 0 < 2*m := mul_pos (by norm_num) (width_pos _)
  have h := pair_estimate w ht hn S (2*m)
  apply le_of_mul_le_mul_left _ hm
  dsimp [m] at h ⊢
  linarith only [h]

#print axioms pair_gap

#print axioms blocked_overlap
#print axioms pair_estimate

end
end MIPStar.Connes.Binary
