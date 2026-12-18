/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# MatrixKit.Finite

Mathlib-native proofs of elementary finite combinatorics and scalar inequalities:
finite medians, finite variance minimization, class minimum representatives,
potential termination, maximal finite matchings, random-sign second moments,
root-mean-square triangle bound, and elementary high-relation scalar inequalities.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open Finset
open scoped BigOperators

/-! ## Finite Median & Variance -/

theorem exists_finite_median {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∃ m : ℝ,
      2 * (univ.filter (fun i => a i < m)).card ≤ Fintype.card ι ∧
      2 * (univ.filter (fun i => m < a i)).card ≤ Fintype.card ι := by
  classical
  by_cases hne : IsEmpty ι
  · exact ⟨0, by simp, by simp⟩
  haveI : Nonempty ι := not_isEmpty_iff.mp hne
  let S : Finset ℝ := univ.image a
  let T : Finset ℝ := S.filter (fun x => 2 * (univ.filter (fun i => x < a i)).card ≤ Fintype.card ι)
  have hTne : T.Nonempty := by
    obtain ⟨m, hmS, hmmax⟩ := S.exists_max_image id (univ_nonempty.image a)
    refine ⟨m, mem_filter.mpr ⟨hmS, ?_⟩⟩
    have hemp : univ.filter (fun i => m < a i) = ∅ := by
      rw [filter_eq_empty_iff]
      intro i _
      exact not_lt.mpr (hmmax (a i) (mem_image_of_mem a (mem_univ i)))
    simp [hemp]
  obtain ⟨m, hmT, hmmin⟩ := T.exists_min_image id hTne
  have hmS : m ∈ S := (mem_filter.mp hmT).1
  have hgt : 2 * (univ.filter (fun i => m < a i)).card ≤ Fintype.card ι := (mem_filter.mp hmT).2
  refine ⟨m, ?_, hgt⟩
  by_cases hlt : (univ.filter (fun i => a i < m)).Nonempty
  · obtain ⟨i₀, hi₀, hi₀max⟩ := (univ.filter (fun i => a i < m)).exists_max_image a hlt
    have hai₀_lt : a i₀ < m := (mem_filter.mp hi₀).2
    have hnotT : a i₀ ∉ T := fun h => not_le.mpr hai₀_lt (hmmin (a i₀) h)
    have hbig : Fintype.card ι < 2 * (univ.filter (fun i => a i₀ < a i)).card := by
      have hmem : a i₀ ∈ S := mem_image_of_mem a (mem_univ i₀)
      by_contra hle
      exact hnotT (mem_filter.mpr ⟨hmem, not_lt.mp hle⟩)
    have hdisj : Disjoint (univ.filter (fun i => a i < m)) (univ.filter (fun i => a i₀ < a i)) := by
      rw [disjoint_filter]
      intro i _ h1 h2
      have hle : a i ≤ a i₀ := hi₀max i (mem_filter.mpr ⟨mem_univ i, h1⟩)
      linarith
    have hsum : (univ.filter (fun i => a i < m)).card +
        (univ.filter (fun i => a i₀ < a i)).card ≤ Fintype.card ι := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_univ _
    omega
  · rw [not_nonempty_iff_eq_empty] at hlt
    simp [hlt]

theorem finite_sum_sub_mean {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    ∑ i, (a i - (∑ j, a j) / (Fintype.card ι : ℝ)) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard, sub_self]

theorem finite_sum_sq_sub_mean_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (m : ℝ) :
    (∑ i, (a i - (∑ j, a j) / (Fintype.card ι : ℝ)) ^ 2) ≤ ∑ i, (a i - m) ^ 2 := by
  by_cases hne : IsEmpty ι
  · simp
  haveI : Nonempty ι := not_isEmpty_iff.mp hne
  set μ : ℝ := (∑ j, a j) / (Fintype.card ι : ℝ)
  have h0 : ∑ i, (a i - μ) = 0 := finite_sum_sub_mean a
  have hexp : ∑ i, (a i - m) ^ 2 =
      (∑ i, (a i - μ) ^ 2) + 2 * (μ - m) * (∑ i, (a i - μ)) + ∑ _i : ι, (μ - m) ^ 2 := by
    have hpt : ∀ i : ι, (a i - m) ^ 2 = (a i - μ) ^ 2 + 2 * (μ - m) * (a i - μ) + (μ - m) ^ 2 :=
      fun i => by ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
  rw [hexp, h0, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-! ## Finite Class Minimum & Potential Termination -/

theorem exists_finite_class_minimum {μ : Type*} [Fintype μ] (r : μ → μ → Prop)
    (he : Equivalence r) (w : μ → Nat) :
    ∃ o : μ → μ,
      (∀ i, r i (o i)) ∧
      (∀ i j, r i j → o i = o j) ∧
      (∀ i j, r i j → w (o i) ≤ w j) ∧
      (∀ i, o (o i) = o i) := by
  classical
  let s : Setoid μ := ⟨r, he⟩
  have hpick : ∀ q : Quotient s, ∃ y : μ, Quotient.mk s y = q ∧
      ∀ z : μ, Quotient.mk s z = q → w y ≤ w z := by
    intro q
    let S : Finset μ := univ.filter (fun z => Quotient.mk s z = q)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hne : S.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ x, rfl⟩⟩
    obtain ⟨y, hyS, hymin⟩ := S.exists_min_image w hne
    exact ⟨y, (mem_filter.mp hyS).2, fun z hz => hymin z (mem_filter.mpr ⟨mem_univ z, hz⟩)⟩
  choose rep hrep_mk hrep_min using hpick
  refine ⟨fun i => rep (Quotient.mk s i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact Quotient.exact (hrep_mk (Quotient.mk s i)).symm
  · intro i j hij
    dsimp only
    rw [Quotient.sound (s := s) hij]
  · intro i j hij
    exact hrep_min (Quotient.mk s i) j (Quotient.sound (s := s) hij).symm
  · intro i
    dsimp only
    rw [hrep_mk (Quotient.mk s i)]

theorem exists_finite_terminal_path {X : Type*} (potential : X → ℝ) (terminal : X → Prop)
    (step : X → X → Prop) {δ : ℝ} (hδ : 0 < δ) (hupper : ∀ x, potential x ≤ 1)
    (hnext : ∀ x, ¬terminal x → ∃ y, step x y ∧ potential x + δ ≤ potential y)
    (N : Nat) :
    ∀ start : X, 1 - (N : ℝ) * δ ≤ potential start →
      ∃ n ≤ N, ∃ path : Nat → X,
        path 0 = start ∧ terminal (path n) ∧ ∀ i < n, step (path i) (path (i + 1)) := by
  induction N with
  | zero =>
    intro start hbudget
    by_cases ht : terminal start
    · exact ⟨0, le_rfl, fun _ => start, rfl, ht, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · obtain ⟨y, _, hy⟩ := hnext start ht
      have h1 := hupper y
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hbudget
      linarith
  | succ N ih =>
    intro start hbudget
    by_cases ht : terminal start
    · exact ⟨0, Nat.zero_le _, fun _ => start, rfl, ht, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · obtain ⟨y, hxy, hy⟩ := hnext start ht
      have hbud' : 1 - (N : ℝ) * δ ≤ potential y := by
        push_cast at hbudget
        linarith
      obtain ⟨n, hn, path, hp0, hterm, hstep⟩ := ih y hbud'
      refine ⟨n + 1, Nat.succ_le_succ hn, fun k => match k with | 0 => start | k + 1 => path k,
        rfl, hterm, ?_⟩
      intro i hi
      cases i with
      | zero => simpa [hp0] using hxy
      | succ i => exact hstep i (Nat.lt_of_succ_lt_succ hi)

/-! ## Finite Pair Matching -/

section Matching
variable {μ : Type*} [DecidableEq μ]

def finitePairEndpoints (e : μ × μ) : Finset μ := {e.1, e.2}
def finiteMatchingVertices (M : Finset (μ × μ)) : Finset μ := M.biUnion finitePairEndpoints

def IsFinitePairMatching (R : μ → μ → Prop) (M : Finset (μ × μ)) : Prop :=
  (∀ e ∈ M, R e.1 e.2 ∧ e.1 ≠ e.2) ∧
    (M : Set (μ × μ)).Pairwise (fun e f => Disjoint (finitePairEndpoints e) (finitePairEndpoints f))

@[simp] theorem mem_finitePairEndpoints (e : μ × μ) (v : μ) :
    v ∈ finitePairEndpoints e ↔ v = e.1 ∨ v = e.2 := by simp [finitePairEndpoints]

@[simp] theorem mem_finiteMatchingVertices (M : Finset (μ × μ)) (v : μ) :
    v ∈ finiteMatchingVertices M ↔ ∃ e ∈ M, v = e.1 ∨ v = e.2 := by
  simp [finiteMatchingVertices]

theorem exists_finitePairMatching_cover [Fintype μ] (R : μ → μ → Prop) :
    ∃ M : Finset (μ × μ), IsFinitePairMatching R M ∧
      ∀ i j, R i j → i ≠ j → i ∈ finiteMatchingVertices M ∨ j ∈ finiteMatchingVertices M := by
  classical
  let S : Finset (Finset (μ × μ)) := univ.filter (IsFinitePairMatching R)
  have hne : S.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [IsFinitePairMatching]⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image Finset.card hne
  have hM : IsFinitePairMatching R M := (mem_filter.mp hMS).2
  refine ⟨M, hM, ?_⟩
  intro i j hij hneij
  by_contra hcov
  push_neg at hcov
  have hdisj : ∀ e ∈ M, Disjoint (finitePairEndpoints (i, j)) (finitePairEndpoints e) := by
    intro e he
    rw [disjoint_left]
    intro v hv1 hv2
    simp only [mem_finitePairEndpoints] at hv1 hv2
    rcases hv1 with rfl | rfl
    · exact hcov.1 (mem_finiteMatchingVertices M v |>.mpr ⟨e, he, hv2⟩)
    · exact hcov.2 (mem_finiteMatchingVertices M v |>.mpr ⟨e, he, hv2⟩)
  have hnotmem : (i, j) ∉ M := fun h =>
    hcov.1 (mem_finiteMatchingVertices M i |>.mpr ⟨(i, j), h, Or.inl rfl⟩)
  have hM' : IsFinitePairMatching R (insert (i, j) M) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | heM
      · exact ⟨hij, hneij⟩
      · exact hM.1 e heM
    · intro e he f hf hef
      rcases mem_insert.mp (mem_coe.mp he) with rfl | heM <;>
        rcases mem_insert.mp (mem_coe.mp hf) with rfl | hfM
      · exact absurd rfl hef
      · exact hdisj f hfM
      · exact (hdisj e heM).symm
      · exact hM.2 heM hfM hef
  have hcard : (insert (i, j) M).card ≤ M.card :=
    hMmax (insert (i, j) M) (mem_filter.mpr ⟨mem_univ _, hM'⟩)
  rw [card_insert_of_notMem hnotmem] at hcard
  omega

theorem finitePairMatching_endpoint_weight {R : μ → μ → Prop} {M : Finset (μ × μ)}
    (hM : IsFinitePairMatching R M) (w : μ → ℝ) :
    ∑ i ∈ finiteMatchingVertices M, w i = ∑ e ∈ M, (w e.1 + w e.2) := by
  rw [finiteMatchingVertices, sum_biUnion hM.2]
  refine sum_congr rfl fun e he => ?_
  rw [finitePairEndpoints, sum_pair (hM.1 e he).2]

theorem finitePairMatching_fst_injective {R : μ → μ → Prop} {M : Finset (μ × μ)}
    (hM : IsFinitePairMatching R M) : Function.Injective (fun e : M => e.val.1) := by
  intro e f hef
  by_contra hne
  have hdisj := hM.2 e.2 f.2 (Subtype.coe_ne_coe.mpr hne)
  exact (disjoint_left.mp hdisj) (mem_finitePairEndpoints e.1 e.1.1 |>.mpr (Or.inl rfl))
    (mem_finitePairEndpoints f.1 e.1.1 |>.mpr (Or.inl hef))

theorem finitePairMatching_snd_injective {R : μ → μ → Prop} {M : Finset (μ × μ)}
    (hM : IsFinitePairMatching R M) : Function.Injective (fun e : M => e.val.2) := by
  intro e f hef
  by_contra hne
  have hdisj := hM.2 e.2 f.2 (Subtype.coe_ne_coe.mpr hne)
  exact (disjoint_left.mp hdisj) (mem_finitePairEndpoints e.1 e.1.2 |>.mpr (Or.inr rfl))
    (mem_finitePairEndpoints f.1 e.1.2 |>.mpr (Or.inr hef))

end Matching

/-! ## Finite Random Signs & Root-Mean-Square Triangle -/

def finiteSign (b : Bool) : ℝ := if b then 1 else -1

theorem finiteSign_not (b : Bool) : finiteSign (!b) = -finiteSign b := by
  cases b <;> norm_num [finiteSign]

theorem finiteSign_sq (b : Bool) : finiteSign b ^ 2 = 1 := by
  cases b <;> norm_num [finiteSign]

noncomputable def finiteSignFlip {ι : Type*} (i : ι) : (ι → Bool) ≃ (ι → Bool) := by
  classical
  exact {
    toFun := fun ε j => if j = i then !(ε j) else ε j
    invFun := fun ε j => if j = i then !(ε j) else ε j
    left_inv := fun ε => by funext j; by_cases h : j = i <;> simp [h]
    right_inv := fun ε => by funext j; by_cases h : j = i <;> simp [h]
  }

noncomputable def finiteSignSum {ι : Type*} [Fintype ι] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) (ε : ι → Bool) : E :=
  ∑ i, finiteSign (ε i) • v i

theorem finiteSignSum_map {ι : Type*} [Fintype ι] {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F) (v : ι → E) (ε : ι → Bool) :
    f (finiteSignSum v ε) = finiteSignSum (fun i => f (v i)) ε := by
  simp [finiteSignSum, map_sum, map_smul]

theorem finiteSign_expect_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (𝔼 ε : ι → Bool, finiteSign (ε i) * finiteSign (ε j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, ← sq, finiteSign_sq]
    exact Finset.expect_const (Finset.univ_nonempty) (1 : ℝ)
  · simp only [h, ↓reduceIte]
    have hneg : (𝔼 ε : ι → Bool, finiteSign (ε i) * finiteSign (ε j)) =
        -(𝔼 ε : ι → Bool, finiteSign (ε i) * finiteSign (ε j)) := by
      have hbij : (𝔼 ε : ι → Bool, finiteSign (ε i) * finiteSign (ε j)) =
          𝔼 ε : ι → Bool, finiteSign (finiteSignFlip i ε i) * finiteSign (finiteSignFlip i ε j) := by
        simp only [expect_univ]
        congr 1
        exact (Equiv.sum_comp (finiteSignFlip i) (fun ε : ι → Bool =>
          finiteSign (ε i) * finiteSign (ε j))).symm
      conv_lhs => rw [hbij, expect_univ]
      conv_rhs => rw [expect_univ, ← smul_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun ε _ => ?_
      have h1 : finiteSignFlip i ε i = !(ε i) := by simp [finiteSignFlip]
      have h2 : finiteSignFlip i ε j = ε j := by simp [finiteSignFlip, Ne.symm h]
      rw [h1, h2, finiteSign_not, neg_mul]
    linarith

theorem finiteSignSum_expect_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : ι → H) :
    (𝔼 ε : ι → Bool, ‖finiteSignSum v ε‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  have hexp : ∀ ε : ι → Bool,
      ‖finiteSignSum v ε‖ ^ 2 =
        ∑ i, ∑ j, (finiteSign (ε i) * finiteSign (ε j)) * (inner ℂ (v i) (v j)).re := by
    intro ε
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), finiteSignSum, sum_inner]
    simp_rw [inner_sum]
    have hpt : ∀ i j : ι,
        (inner ℂ (finiteSign (ε i) • v i) (finiteSign (ε j) • v j)).re =
          (finiteSign (ε i) * finiteSign (ε j)) * (inner ℂ (v i) (v j)).re := fun i j => by
      rw [← Complex.coe_smul (finiteSign (ε i)), ← Complex.coe_smul (finiteSign (ε j)),
        inner_smul_left, inner_smul_right]
      simp only [Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun j _ => hpt i j
  simp_rw [hexp, expect_sum_comm, ← Finset.expect_mul, finiteSign_expect_mul]
  refine sum_congr rfl fun i _ => ?_
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

theorem sqrt_expect_sq_le_of_pointwise {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f g : Ω → ℝ) (c β : ℝ) (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω)
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hfg : ∀ ω, f ω ≤ c * g ω + β) :
    Real.sqrt (𝔼 ω, f ω ^ 2) ≤ c * Real.sqrt (𝔼 ω, g ω ^ 2) + β := by
  have hcard : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hEg0 : 0 ≤ 𝔼 ω, g ω ^ 2 := expect_nonneg fun ω _ => sq_nonneg _
  have hcs : (𝔼 ω, g ω) ≤ Real.sqrt (𝔼 ω, g ω ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    simp only [expect_univ, NNRat.smul_def]
    push_cast
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Ω) (fun ω => g ω) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h1
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul]
    rw [div_le_div_iff₀ (sq_pos_of_pos hcard) hcard]
    nlinarith
  have hsq : (𝔼 ω, f ω ^ 2) ≤ (c * Real.sqrt (𝔼 ω, g ω ^ 2) + β) ^ 2 := by
    calc (𝔼 ω, f ω ^ 2)
        ≤ 𝔼 ω, (c * g ω + β) ^ 2 :=
          expect_le_expect fun ω _ => pow_le_pow_left₀ (hf ω) (hfg ω) 2
      _ = c ^ 2 * (𝔼 ω, g ω ^ 2) + 2 * c * β * (𝔼 ω, g ω) + β ^ 2 := by
          have hpt : ∀ ω, (c * g ω + β) ^ 2 = c ^ 2 * g ω ^ 2 + 2 * c * β * g ω + β ^ 2 :=
            fun ω => by ring
          simp_rw [hpt, expect_add_distrib, ← Finset.mul_expect,
            Finset.expect_const (Finset.univ_nonempty)]
      _ ≤ c ^ 2 * (𝔼 ω, g ω ^ 2) + 2 * c * β * Real.sqrt (𝔼 ω, g ω ^ 2) + β ^ 2 := by
          gcongr
      _ = (c * Real.sqrt (𝔼 ω, g ω ^ 2) + β) ^ 2 := by
          rw [add_sq, mul_pow, Real.sq_sqrt hEg0]; ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-! ## Elementary Scalar Inequalities -/

theorem highRelation_triple_overlap (a b c rho : ℝ) (hrho : 0 ≤ rho)
    (hab : (1 - 2 * rho) * max a b ≤ min a b)
    (hbc : (1 - 2 * rho) * max b c ≤ min b c) :
    (1 - 4 * rho) * max (max a b) c ≤ min a b + min b c - b := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2
  · simp [max_eq_right h1, min_eq_left h1, max_eq_right h2, min_eq_left h2,
      max_eq_right (h1.trans h2)] at hab hbc ⊢
    nlinarith [mul_nonneg hrho (sub_nonneg.mpr h2)]
  · rcases le_total a c with h3 | h3
    · simp [max_eq_right h1, min_eq_left h1, max_eq_left h2, min_eq_right h2,
        max_eq_left h2] at hab hbc ⊢
      linarith
    · simp [max_eq_right h1, min_eq_left h1, max_eq_left h2, min_eq_right h2,
        max_eq_left h2] at hab hbc ⊢
      linarith
  · rcases le_total a c with h3 | h3
    · simp [max_eq_left h1, min_eq_right h1, max_eq_right h2, min_eq_left h2,
        max_eq_right h3] at hab hbc ⊢
      linarith
    · simp [max_eq_left h1, min_eq_right h1, max_eq_right h2, min_eq_left h2,
        max_eq_left h3] at hab hbc ⊢
      linarith
  · simp [max_eq_left h1, min_eq_right h1, max_eq_left h2, min_eq_right h2,
      max_eq_left (h2.trans h1)] at hab hbc ⊢
    nlinarith [mul_nonneg hrho (sub_nonneg.mpr h1)]

theorem highRelation_low_product_impossible (rho M x y : ℝ) (hsmall : rho ≤ 1 / 1024)
    (hM : 0 < M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hmass : (1 - 4 * rho) * M ≤ x ^ 2) (herror : y ^ 2 ≤ 144 * rho * M)
    (hlow : (1 - rho) * x ≤ y) : False := by
  have h1 : (1 - rho) ^ 2 * x ^ 2 ≤ y ^ 2 := by
    have := pow_le_pow_left₀ (by nlinarith) hlow 2
    rwa [mul_pow] at this
  have h2 : (1 - rho) ^ 2 * ((1 - 4 * rho) * M) ≤ (1 - rho) ^ 2 * x ^ 2 :=
    mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
  have h3 : ((1 - rho) ^ 2 * (1 - 4 * rho) - 144 * rho) * M ≤ 0 := by linarith
  have h4 : 0 < (1 - rho) ^ 2 * (1 - 4 * rho) - 144 * rho := by
    have hpos : 0 < 1 - rho := by linarith
    have hpos4 : 0 < 1 - 4 * rho := by linarith
    have hsq : (1 - 1 / 1024 : ℝ) ^ 2 ≤ (1 - rho) ^ 2 := by nlinarith
    nlinarith
  nlinarith

end MIPStar.Connes.MatrixKit

namespace MIPStar.Connes.AltPort
export MIPStar.Connes.MatrixKit (
  exists_finite_median finite_sum_sub_mean finite_sum_sq_sub_mean_le
  exists_finite_class_minimum exists_finite_terminal_path
  finitePairEndpoints finiteMatchingVertices IsFinitePairMatching
  mem_finitePairEndpoints mem_finiteMatchingVertices
  exists_finitePairMatching_cover finitePairMatching_endpoint_weight
  finitePairMatching_fst_injective finitePairMatching_snd_injective
  finiteSign finiteSign_not finiteSign_sq finiteSignFlip finiteSignSum finiteSignSum_map
  finiteSign_expect_mul finiteSignSum_expect_norm_sq
  sqrt_expect_sq_le_of_pointwise
  highRelation_triple_overlap highRelation_low_product_impossible
)
end MIPStar.Connes.AltPort
