import Connes.GapFormal.Games

/-! Dinur/paper/power.tex, thm:rate. Averaging a tested set and a fresh position
induces the uniform law on sets of the next cardinality. -/
noncomputable section
namespace MIPStar.GapFormal
open Finset
set_option maxHeartbeats 800000

variable {n j : ℕ}

/-- All sets of j tests out of n (thm:rate). -/
def sets (n j : ℕ) := powersetCard j (univ : Finset (Fin n))

/-- Identify the layer of sets of size j (thm:rate). -/
lemma mem_sets {T : Finset (Fin n)} : T ∈ sets n j ↔ T.card = j := by
  simp [sets]

/-- Every layer through the full set has positive cardinality (thm:rate). -/
lemma sets_pos (h : j ≤ n) : (0 : ℝ) < (sets n j).card := by
  apply Nat.cast_pos.mpr
  rw [sets, card_pos, powersetCard_nonempty, card_univ, Fintype.card_fin]
  exact h

/-- Uniform mean over all tested sets of size j. It is zero when j exceeds n (thm:rate). -/
def layer (j : ℕ) (f : Finset (Fin n) → ℝ) :=
  (∑ T ∈ sets n j, f T) / (sets n j).card

/-- The empty layer evaluates its payoff on the empty set (thm:rate). -/
lemma layer_zero (f : Finset (Fin n) → ℝ) : layer 0 f = f ∅ := by
  simp [layer, sets]

/-- The last layer evaluates its payoff on the full set (thm:rate). -/
lemma layer_all (f : Finset (Fin n) → ℝ) : layer n f = f univ := by
  have h : sets n n = {univ} := by simpa [sets] using powersetCard_self (univ : Finset (Fin n))
  simp [layer,h]

/-- Layer averaging preserves subtraction (thm:rate). -/
lemma layer_sub (f g : Finset (Fin n) → ℝ) :
    layer j (fun T => f T - g T) = layer j f - layer j g := by
  simp only [layer, sum_sub_distrib, sub_div]

/-- Scalars commute with layer averaging (thm:rate). -/
lemma layer_scale (r : ℝ) (f : Finset (Fin n) → ℝ) :
    layer j (fun T => r * f T) = r * layer j f := by
  simp only [layer, ← Finset.mul_sum, mul_div_assoc]

/-- A nonempty layer preserves a constant payoff (thm:rate). -/
lemma layer_const (h : j ≤ n) (r : ℝ) : layer j (fun _ : Finset (Fin n) => r) = r := by
  rw [layer, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (sets_pos h).ne']

/-- Layer averaging preserves pointwise order (thm:rate). -/
lemma layer_mono {f g : Finset (Fin n) → ℝ} (h : ∀ T, T.card = j → f T ≤ g T) :
    layer j f ≤ layer j g :=
  div_le_div_of_nonneg_right (sum_le_sum fun T ht => h T (mem_sets.mp ht)) (Nat.cast_nonneg _)

/-- Count the positions available for a fresh test (thm:rate). -/
lemma compl_size {T : Finset (Fin n)} (h : T.card = j) :
    (Tᶜ.card : ℝ) = (n:ℝ) - j := by
  have hj := T.card_le_univ
  rw [Fintype.card_fin] at hj
  rw [card_compl, Fintype.card_fin, Nat.cast_sub hj, h]

/-- Double counting incidences between consecutive sizes of tested sets (thm:rate). -/
lemma sum_insertions (j : ℕ) (f : Finset (Fin n) → ℝ) :
    (∑ T ∈ sets n j, ∑ i ∈ Tᶜ, f (insert i T)) =
      ((j:ℝ)+1) * ∑ U ∈ sets n (j+1), f U := by
  have he : (∑ T ∈ sets n j, ∑ i ∈ Tᶜ, f (insert i T)) =
      ∑ U ∈ sets n (j+1), ∑ _i ∈ U, f U := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩)
      ?_ ?_ ?_ ?_ (by intros; rfl)
    · rintro ⟨T,i⟩ hi
      simp only [mem_sigma, mem_sets, mem_compl] at hi ⊢
      exact ⟨by rw [card_insert_of_notMem hi.2, hi.1], mem_insert_self ..⟩
    · rintro ⟨T,i⟩ hi
      simp only [mem_sigma, mem_sets, mem_compl] at hi ⊢
      exact ⟨by rw [card_erase_of_mem hi.2, hi.1, Nat.add_sub_cancel], notMem_erase _ _⟩
    · rintro ⟨T,i⟩ hi
      simp only [mem_sigma, mem_compl] at hi
      simp [hi.2]
    · rintro ⟨T,i⟩ hi
      simp only [mem_sigma] at hi
      simp [insert_erase hi.2]
  rw [he, Finset.mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [sum_const, nsmul_eq_mul, mem_sets.mp hU, Nat.cast_add, Nat.cast_one]

/-- Double-count edges between consecutive layers (thm:rate). -/
lemma edge_count :
    ((j:ℝ)+1) * (sets n (j+1)).card = ((n:ℝ)-j) * (sets n j).card := by
  have h := sum_insertions j (fun _ : Finset (Fin n) => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun T hT => compl_size (mem_sets.mp hT)

/-- Inserting a fresh position samples the next layer uniformly (thm:rate). -/
lemma layer_insert (h : j < n) (f : Finset (Fin n) → ℝ) :
    layer j (fun T => ∑ i ∈ Tᶜ, f (insert i T)) = ((n:ℝ)-j) * layer (j+1) f := by
  have h₁ := sets_pos h.le
  have h₂ := sets_pos (Nat.succ_le_of_lt h)
  rw [layer, sum_insertions, layer, ← mul_div_assoc, div_eq_div_iff h₁.ne' h₂.ne']
  rw [mul_right_comm, edge_count, mul_right_comm]

/-- The mean unnormalized rejection count has a simple expression in two survival rates
(thm:rate). -/
theorem layer_drop (h : j < n) (f : Finset (Fin n) → ℝ) :
    layer j (fun T => ∑ i ∈ Tᶜ, (f T - f (insert i T))) =
      ((n:ℝ)-j) * (layer j f - layer (j+1) f) := by
  have he : layer j (fun T => ∑ _i ∈ Tᶜ, f T) = ((n:ℝ)-j) * layer j f := by
    rw [← layer_scale]
    unfold layer
    congr 1
    exact sum_congr rfl fun T hT => by
      simp only [sum_const, nsmul_eq_mul, compl_size (mem_sets.mp hT)]
  simp only [sum_sub_distrib, layer_sub, he, layer_insert h, mul_sub]

/-- A nonnegative decreasing set function has decreasing layer averages (thm:rate). -/
lemma layer_antitone {f : Finset (Fin n) → ℝ} (hf : Antitone f) (hn : ∀ T, 0 ≤ f T) :
    Antitone (fun j => layer j f) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases hj : j < n
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < n - (j:ℝ) by
      exact sub_pos.mpr (by exact_mod_cast hj))
    rw [← layer_drop hj]
    exact div_nonneg (sum_nonneg fun T _ => sum_nonneg fun i _ =>
      sub_nonneg.mpr (hf (subset_insert _ _))) (Nat.cast_nonneg _)
  · have he : sets n (j+1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T ht
      have h := T.card_le_univ
      rw [Fintype.card_fin, mem_sets.mp ht] at h
      omega
    simp only [layer, he, sum_empty, zero_div]
    exact div_nonneg (sum_nonneg fun T _ => hn T) (Nat.cast_nonneg _)

#print axioms layer_drop
end MIPStar.GapFormal
