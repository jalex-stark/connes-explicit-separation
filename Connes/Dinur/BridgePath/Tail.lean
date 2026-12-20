import Connes.Dinur.BridgePath.Counting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! Exact finite tail count. For a fixed nontrivial character, one fourth
of all ordered column pairs are missed. The proof uses only integer counts. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath.Tail
open Finset

variable {Ω U : Type} [Fintype Ω] [Fintype U]

def miss (hit : Ω → Bool) := univ.filter (fun z => ¬ hit z = true)
def pass (hit : Ω → Bool) := univ.filter (fun z => hit z = true)

def detect (f : U → Bool) (z : U × U) := f z.1 || f z.2

theorem quarter [AddGroup U] {f : U → Bool} (hf : Parity f) (hn : ∃ u, f u = true) :
    4 * (miss (detect f)).card = Fintype.card (U × U) := by
  let M := univ.filter (fun x : U => (!f x) = true)
  have h : freq unif (fun u => !(f u)) = 1/2 := by
    rw [freq_not (unif_total U), parity_half hf hn]
    norm_num
  have hu : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [freq_card, div_eq_iff hu.ne'] at h
  have n : 2*M.card = Fintype.card U := by
    have hr : (2 : ℝ) * M.card = Fintype.card U := by
      change (M.card : ℝ) = _ at h
      linarith only [h]
    exact_mod_cast hr
  have eq : miss (detect f) = M ×ˢ M := by
    ext z
    simp [miss, detect, M, not_or]
  rw [eq, card_product, Fintype.card_prod, ← n]
  ring

theorem triple {hit : Ω → Bool} (h : 4 * (miss hit).card = Fintype.card Ω) :
    4 * (pass hit).card = 3 * Fintype.card Ω := by
  have hsum : (pass hit).card + (miss hit).card = Fintype.card Ω :=
    (card_filter_add_card_filter_not (s := univ) (fun z => hit z = true)).trans card_univ
  omega

def pattern {K : ℕ} (hit : Ω → Bool) (s : Finset (Fin K)) : Finset (Fin K → Ω) :=
  Fintype.piFinset fun j => if j ∈ s then pass hit else miss hit

theorem pattern_count {hit : Ω → Bool} (h : 4 * (miss hit).card = Fintype.card Ω)
    {K : ℕ} (s : Finset (Fin K)) :
    4^K * (pattern hit s).card = Fintype.card Ω ^ K * 3^s.card := by
  have hk : (4 : ℕ)^K = ∏ _ : Fin K, (4 : ℕ) := by simp
  rw [pattern, Fintype.card_piFinset, hk, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ j : Fin K, Fintype.card Ω * (if j ∈ s then 3 else 1) := by
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ s
      · rw [if_pos hj, if_pos hj, triple h, mul_comm]
      · rw [if_neg hj, if_neg hj, h, mul_one]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq s (fun _ => 3)]
      simp

def support {K : ℕ} (hit : Ω → Bool) (D : Fin K → Ω) :=
  univ.filter (fun j => hit (D j) = true)

def bad (hit : Ω → Bool) (K d : ℕ) :=
  univ.filter (fun D : Fin K → Ω => (support hit D).card < d)

theorem own_pattern {K : ℕ} (hit : Ω → Bool) (D : Fin K → Ω) :
    D ∈ pattern hit (support hit D) := by
  refine Fintype.mem_piFinset.mpr fun j => ?_
  by_cases h : hit (D j) = true
  · rw [if_pos (show j ∈ support hit D from mem_filter.mpr ⟨mem_univ _,h⟩)]
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  · rw [if_neg (show j ∉ support hit D from fun hj => h (mem_filter.mp hj).2)]
    exact mem_filter.mpr ⟨mem_univ _,h⟩

/-- A union over the possible positions of the hits. The result holds even
for d>K because the extra binomial coefficients are zero. -/
theorem count {hit : Ω → Bool} (h : 4 * (miss hit).card = Fintype.card Ω) (K d : ℕ) :
    4^K * (bad hit K d).card ≤
      Fintype.card Ω ^ K * ∑ i ∈ range d, K.choose i * 3^i := by
  classical
  let sets (i : ℕ) := (univ : Finset (Fin K)).powersetCard i
  let group (i : ℕ) := (sets i).biUnion (pattern hit)
  have incl : bad hit K d ⊆ (range d).biUnion group := by
    intro D hD
    refine mem_biUnion.mpr ⟨(support hit D).card, mem_range.mpr (mem_filter.mp hD).2, ?_⟩
    exact mem_biUnion.mpr ⟨support hit D, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
      own_pattern hit D⟩
  have bound : (bad hit K d).card ≤
      ∑ i ∈ range d, ∑ s ∈ sets i, (pattern hit s).card := by
    refine (card_le_card incl).trans (Finset.card_biUnion_le.trans ?_)
    exact sum_le_sum fun _ _ => Finset.card_biUnion_le
  refine (Nat.mul_le_mul_left (4^K) bound).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  calc
    _ = ∑ _s ∈ sets i, Fintype.card Ω ^ K * 3^i := by
      refine sum_congr rfl fun s hs => ?_
      rw [pattern_count h, (mem_powersetCard.mp hs).2]
    _ = _ := by
      simp only [sets, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
      ring

#print axioms quarter
#print axioms count
end MIPStar.Connes.Dinur.BridgePath.Tail
