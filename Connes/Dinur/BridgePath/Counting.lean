import Connes.Dinur.BridgePath.Average
import Connes.Dinur.BridgePath.Spectral

/-! Classical counting for additive characters, also after omitting a
quarter of an additive space. True is the negative character value. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Finset

variable {U R Ω A B : Type}

def Parity [Add U] (f : U → Bool) : Prop := ∀ x y, f (x+y) = (f x ^^ f y)

theorem Parity.xor [Add U] {f g : U → Bool} (hf : Parity f) (hg : Parity g) :
    Parity (fun x => f x ^^ g x) := by
  intro x y
  simp only [hf x y, hg x y]
  cases f x <;> cases f y <;> cases g x <;> cases g y <;> rfl

theorem Parity.comp [AddGroup U] [AddGroup R] {f : U → Bool} (hf : Parity f) (i : R →+ U) :
    Parity (fun r => f (i r)) := by
  intro x y
  simpa only [map_add] using hf (i x) (i y)

variable [Fintype Ω]

def unif (_o : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

theorem unif_nn (o : Ω) : 0 ≤ unif o := by unfold unif; positivity

theorem unif_total (Ω : Type) [Fintype Ω] [Nonempty Ω] : ∑ o : Ω, unif o = 1 := by
  have h : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp [unif, h.ne']

theorem freq_not {p : Ω → ℝ} (hp : ∑ o, p o = 1) (f : Ω → Bool) :
    freq p (fun o => !(f o)) = 1 - freq p f := by
  apply eq_sub_iff_add_eq.mpr
  rw [freq, freq, ← Finset.sum_add_distrib, ← hp]
  refine sum_congr rfl fun o _ => ?_
  by_cases h : f o = true <;> simp [h]

theorem freq_zero {f : Ω → Bool} (h : ∀ o, f o = false) (p : Ω → ℝ) : freq p f = 0 := by
  simp [freq, h]

theorem freq_unif (f : Ω → Bool) :
    freq unif f = (∑ o, if f o then (1 : ℝ) else 0) / Fintype.card Ω := by
  simp only [freq, unif, div_eq_mul_inv, Finset.sum_mul, ite_mul, one_mul, zero_mul]

theorem freq_card (f : Ω → Bool) :
    freq unif f = ((univ.filter (fun o => f o)).card : ℝ) / Fintype.card Ω := by
  rw [freq_unif, ← Finset.sum_filter]
  simp

theorem freq_le_one [Nonempty Ω] (f : Ω → Bool) : freq unif f ≤ 1 := by
  rw [← unif_total Ω, freq]
  exact sum_le_sum fun o _ => by split; exact le_rfl; exact unif_nn _

theorem SignBound.of_success {p : Ω → ℝ} {f : Ω → A → Bool} {g : Ω → B → Bool}
    {bad : A → B → Bool} {k : ℝ}
    (success : ∀ a b, bad a b = false → ∀ o, f o a = g o b)
    (bound : ∀ a b, freq p (fun o => f o a ^^ g o b) ≤ k) : SignBound p f g bad k := by
  intro a b
  change freq p (fun o => f o a ^^ g o b) ≤ _
  cases h : bad a b
  · simp [freq, success a b h]
  · exact bound a b

variable [Fintype U] [AddGroup U]

/-- Translation by a point of negative sign exchanges the two sign classes. -/
theorem parity_half {f : U → Bool} (hf : Parity f) (h : ∃ x, f x = true) :
    freq unif f = 1/2 := by
  obtain ⟨x,hx⟩ := h
  have flip : freq unif f = freq unif (fun y => !(f y)) := by
    rw [freq, ← Equiv.sum_comp (Equiv.addLeft x), freq]
    refine sum_congr rfl fun y _ => ?_
    change (if f (x+y) then unif (x+y) else 0) = _
    simp [hf x y, hx, unif]
  rw [freq_not (unif_total U)] at flip
  linarith only [flip]

theorem parity_le_half {f : U → Bool} (hf : Parity f) : freq unif f ≤ 1/2 := by
  by_cases h : ∃ x, f x = true
  · exact (parity_half hf h).le
  · push Not at h
    rw [freq_zero (fun x => Bool.eq_false_iff.mpr (h x))]
    norm_num

/-- Any uniformly sampled subset retaining at least three quarters of the
space has at most a two-thirds negative fraction for each character. -/
theorem parity_restrict [Fintype R] [Nonempty R] (i : R ↪ U)
    (size : 3 * Fintype.card U ≤ 4 * Fintype.card R) {f : U → Bool} (hf : Parity f) :
    freq unif (fun r => f (i r)) ≤ 2/3 := by
  classical
  have le : (∑ r, if f (i r) then (1 : ℝ) else 0) ≤
      ∑ x, if f x then (1 : ℝ) else 0 := by
    let b (x : U) := if f x then (1 : ℝ) else 0
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (show univ.map i ⊆ (univ : Finset U) from subset_univ _)
      (show ∀ x ∈ (univ : Finset U), x ∉ univ.map i → 0 ≤ b x from
        fun x _ _ => by unfold b; split <;> norm_num)
    rw [Finset.sum_map] at h
    exact h
  have half := parity_le_half hf
  have u : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have r : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have ratio : (3 : ℝ) * Fintype.card U ≤ 4 * Fintype.card R := by exact_mod_cast size
  rw [freq_unif, div_le_iff₀ u] at half
  rw [freq_unif, div_le_iff₀ r]
  linarith only [le, half, ratio]

#print axioms parity_half
#print axioms parity_restrict
end MIPStar.Connes.Dinur.BridgePath
