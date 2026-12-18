module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Elementary finite estimates

Finite order statistics, averaging, selection, matchings and independent signs.
The statements implement the finite interface expected by the Gao–Yu–Zhi
analysis and the games. The proofs here use only Mathlib.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open Finset
open scoped BigOperators

/-- The middle order statistic has at most half the observations strictly on either side. -/
theorem exists_finite_median {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∃ m : ℝ,
      2 * (univ.filter (fun i => a i < m)).card ≤ Fintype.card ι ∧
      2 * (univ.filter (fun i => m < a i)).card ≤ Fintype.card ι := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, by simp, by simp⟩
  | inr h =>
    let t := (Fintype.equivFin ι).symm
    let e := (Tuple.sort (a ∘ t)).trans t
    have mono : Monotone (a ∘ e) := Tuple.monotone_sort (a ∘ t)
    have hn := Fintype.card_pos (α := ι)
    let k : Fin (Fintype.card ι) := ⟨Fintype.card ι / 2, by omega⟩
    refine ⟨a (e k), ?_, ?_⟩
    · have bound : #(univ.filter fun i => a i < a (e k)) ≤ #(Iio k) := by
        refine card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn
        intro i hi
        have lt := (mem_filter.mp hi).2
        apply mem_Iio.mpr
        by_contra! hle
        exact lt.not_ge (by simpa using (mono hle))
      rw [Fin.card_Iio] at bound
      dsimp [k] at bound ⊢
      omega
    · have bound : #(univ.filter fun i => a (e k) < a i) ≤ #(Ioi k) := by
        refine card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn
        intro i hi
        have lt := (mem_filter.mp hi).2
        apply mem_Ioi.mpr
        by_contra! hle
        exact lt.not_ge (by simpa using (mono hle))
      rw [Fin.card_Ioi] at bound
      dsimp [k] at bound ⊢
      omega

/-- A constant mean accounts for the entire sum, also when the family is empty. -/
private theorem centered_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∑ i, (a i - 𝔼 j, a j) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_smul_expect, sub_self]

/-- Subtracting the arithmetic mean leaves zero total. -/
theorem finite_sum_sub_mean {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    ∑ i, (a i - (∑ j, a j) / (Fintype.card ι : ℝ)) = 0 := by
  simpa only [Fintype.expect_eq_sum_div_card] using centered_sum a

/-- Decompose the squared error into orthogonal constant and centered parts. -/
theorem finite_sum_sq_sub_mean_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (m : ℝ) :
    (∑ i, (a i - (∑ j, a j) / (Fintype.card ι : ℝ)) ^ 2) ≤ ∑ i, (a i - m) ^ 2 := by
  rw [← Fintype.expect_eq_sum_div_card]
  let c := 𝔼 i, a i
  have cross : ∑ i, (a i - c) * (2 * (m - c)) = 0 := by
    rw [← sum_mul, centered_sum, zero_mul]
  apply sub_nonneg.mp
  rw [← sum_sub_distrib, ← add_zero (∑ i, ((a i - m) ^ 2 - (a i - c) ^ 2)),
    ← cross, ← sum_add_distrib, cross]
  apply sum_nonneg
  intro i _
  exact le_trans (sq_nonneg (c - m)) (le_of_eq (by ring))

/-- Select one minimum-weight representative per quotient class. -/
theorem exists_finite_class_minimum {μ : Type*} [Fintype μ] (r : μ → μ → Prop)
    (he : Equivalence r) (w : μ → Nat) :
    ∃ o : μ → μ,
      (∀ i, r i (o i)) ∧
      (∀ i j, r i j → o i = o j) ∧
      (∀ i j, r i j → w (o i) ≤ w j) ∧
      (∀ i, o (o i) = o i) := by
  classical
  let s : Setoid μ := ⟨r, he⟩
  let π := Quotient.mk s
  have chooseRep (q : Quotient s) : ∃ x, π x = q ∧ ∀ y, π y = q → w x ≤ w y := by
    let fiber := univ.filter (fun x => π x = q)
    have h : q.out ∈ fiber := mem_filter.mpr ⟨mem_univ _, q.out_eq⟩
    obtain ⟨x, hx, hmin⟩ := fiber.exists_min_image w ⟨_, h⟩
    exact ⟨x, (mem_filter.mp hx).2, fun y hy => hmin y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩
  choose pick hπ best using chooseRep
  refine ⟨pick ∘ π, fun i => Quotient.exact (hπ (π i)).symm, ?_, ?_, ?_⟩
  · exact fun i j hij => congrArg pick (Quotient.sound (s := s) hij)
  · exact fun i j hij => best (π i) j (Quotient.sound (s := s) hij).symm
  · exact fun i => congrArg pick (hπ (π i))

/-- Iterate a deterministic successor until the potential bound forces termination. -/
theorem exists_finite_terminal_path {X : Type*} (potential : X → ℝ) (terminal : X → Prop)
    (step : X → X → Prop) {δ : ℝ} (hδ : 0 < δ) (hupper : ∀ x, potential x ≤ 1)
    (hnext : ∀ x, ¬terminal x → ∃ y, step x y ∧ potential x + δ ≤ potential y)
    (N : Nat) :
    ∀ start : X, 1 - (N : ℝ) * δ ≤ potential start →
      ∃ n ≤ N, ∃ path : Nat → X,
        path 0 = start ∧ terminal (path n) ∧ ∀ i < n, step (path i) (path (i + 1)) := by
  classical
  intro start hs
  have advance (x : X) : ∃ y, ¬terminal x → step x y ∧ potential x + δ ≤ potential y := by
    by_cases h : terminal x
    · exact ⟨x, fun ht => False.elim (ht h)⟩
    obtain ⟨y, hxy⟩ := hnext x h
    exact ⟨y, fun _ => hxy⟩
  choose next stepNext using advance
  let p (i : ℕ) := next^[i] start
  have inc (i : ℕ) (hi : ¬terminal (p i)) :
      step (p i) (p (i+1)) ∧ potential (p i) + δ ≤ potential (p (i+1)) := by
    rw [show p (i+1) = next (p i) from Function.iterate_succ_apply' _ _ _]
    exact stepNext _ hi
  have hit : ∃ i, i ≤ N ∧ terminal (p i) := by
    by_contra! none
    have grow (i : ℕ) (hi : i ≤ N) : potential start + i * δ ≤ potential (p i) := by
      induction i with
      | zero => simp [p]
      | succ i ih =>
        have h := Nat.le_of_succ_le hi
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact (add_le_add_left (ih h) _).trans (inc i (none i h)).2
    linarith only [grow N le_rfl, (inc N (none N le_rfl)).2, hupper (p (N+1)), hs, hδ]
  obtain ⟨hn, ht⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit, hn, p, rfl, ht, ?_⟩
  exact fun i hi => (inc i (fun h => Nat.find_min hit hi ⟨hi.le.trans hn, h⟩)).1

section Matching
variable {μ : Type*} [DecidableEq μ]

/-- The two endpoints of a directed edge, forgetting orientation. -/
def finitePairEndpoints (e : μ × μ) : Finset μ := {e.1, e.2}

/-- Vertices incident to an edge of the given family. -/
def finiteMatchingVertices (M : Finset (μ × μ)) : Finset μ := M.biUnion finitePairEndpoints

/-- A family of loop-free edges of a relation with disjoint endpoint sets. -/
def IsFinitePairMatching (R : μ → μ → Prop) (M : Finset (μ × μ)) : Prop :=
  (∀ e ∈ M, R e.1 e.2 ∧ e.1 ≠ e.2) ∧
    (M : Set (μ × μ)).Pairwise (fun e f => Disjoint (finitePairEndpoints e) (finitePairEndpoints f))

@[simp] theorem mem_finitePairEndpoints (e : μ × μ) (v : μ) :
    v ∈ finitePairEndpoints e ↔ v = e.1 ∨ v = e.2 := by
  rw [finitePairEndpoints, mem_insert, mem_singleton]

@[simp] theorem mem_finiteMatchingVertices (M : Finset (μ × μ)) (v : μ) :
    v ∈ finiteMatchingVertices M ↔ ∃ e ∈ M, v = e.1 ∨ v = e.2 := by
  simp only [finiteMatchingVertices, mem_biUnion, mem_finitePairEndpoints]

/-- A matching maximal under inclusion meets every non-loop edge. -/
theorem exists_finitePairMatching_cover [Fintype μ] (R : μ → μ → Prop) :
    ∃ M : Finset (μ × μ), IsFinitePairMatching R M ∧
      ∀ i j, R i j → i ≠ j → i ∈ finiteMatchingVertices M ∨ j ∈ finiteMatchingVertices M := by
  let family := {M : Finset (μ × μ) | IsFinitePairMatching R M}
  have hempty : ∅ ∈ family := by simp [family, IsFinitePairMatching]
  obtain ⟨M, hM, hmax⟩ := (Set.toFinite family).exists_maximal ⟨_, hempty⟩
  change IsFinitePairMatching R M at hM
  refine ⟨M, hM, ?_⟩
  intro i j hij hne
  by_contra! outside
  have extend : insert (i,j) M ∈ family := by
    refine And.intro ?_ ?_
    · intro e he
      rcases mem_insert.mp he with rfl | h
      · exact ⟨hij, hne⟩
      · exact hM.1 e h
    · rw [coe_insert]
      apply hM.2.insert
      intro e he _
      suffices d : Disjoint (finitePairEndpoints (i,j)) (finitePairEndpoints e) from ⟨d, d.symm⟩
      apply disjoint_left.mpr
      intro v hv hv'
      have used : v ∈ finiteMatchingVertices M := mem_biUnion.mpr ⟨e, he, hv'⟩
      rcases (mem_finitePairEndpoints _ _).mp hv with rfl | rfl
      · exact outside.1 used
      · exact outside.2 used
  have he : (i,j) ∈ M := hmax extend (subset_insert _ _) (mem_insert_self _ _)
  exact outside.1 ((mem_finiteMatchingVertices _ _).mpr ⟨_, he, Or.inl rfl⟩)

/-- Summing over covered vertices counts each endpoint exactly once. -/
theorem finitePairMatching_endpoint_weight {R : μ → μ → Prop} {M : Finset (μ × μ)}
    (hM : IsFinitePairMatching R M) (w : μ → ℝ) :
    ∑ i ∈ finiteMatchingVertices M, w i = ∑ e ∈ M, (w e.1 + w e.2) := by
  rw [finiteMatchingVertices, sum_biUnion hM.2]
  refine sum_congr rfl (fun e he => ?_)
  simp [finitePairEndpoints, (hM.1 e he).2]

/-- Any choice of one endpoint per edge is injective on the matching. -/
private theorem endpoint_injective {R : μ → μ → Prop} {M : Finset (μ × μ)}
    (hM : IsFinitePairMatching R M) (pick : M → μ)
    (hp : ∀ e, pick e ∈ finitePairEndpoints e.val) : Function.Injective pick := by
  intro a b hab
  apply Subtype.ext
  by_contra h
  exact (disjoint_left.mp (hM.2 a.property b.property h) (hp a)) (hab.symm ▸ hp b)

theorem finitePairMatching_fst_injective {R : μ → μ → Prop} {M : Finset (μ × μ)}
    (hM : IsFinitePairMatching R M) : Function.Injective (fun e : M => e.val.1) :=
  endpoint_injective hM _ (fun _ => (mem_finitePairEndpoints _ _).mpr (Or.inl rfl))

theorem finitePairMatching_snd_injective {R : μ → μ → Prop} {M : Finset (μ × μ)}
    (hM : IsFinitePairMatching R M) : Function.Injective (fun e : M => e.val.2) :=
  endpoint_injective hM _ (fun _ => (mem_finitePairEndpoints _ _).mpr (Or.inr rfl))

end Matching

/-! ## Sign averages -/

/-- Encode a Boolean as a real sign. -/
def finiteSign (b : Bool) : ℝ := if b then 1 else -1

theorem finiteSign_not (b : Bool) : finiteSign (!b) = -finiteSign b := by
  cases b <;> simp [finiteSign]

theorem finiteSign_sq (b : Bool) : finiteSign b ^ 2 = 1 := by
  cases b <;> norm_num [finiteSign]

/-- A permutation of the Boolean cube that exchanges the faces at coordinate `i`. -/
noncomputable def finiteSignFlip {ι : Type*} (i : ι) : (ι → Bool) ≃ (ι → Bool) := by
  classical
  exact Equiv.piCongrRight fun j =>
    if j = i then Equiv.swap true false else Equiv.refl Bool

theorem finiteSignFlip_same {ι : Type*} (i : ι) (ε : ι → Bool) :
    finiteSignFlip i ε i = !(ε i) := by
  classical
  simp only [finiteSignFlip, Equiv.piCongrRight_apply, Pi.map_apply]
  cases ε i <;> simp

theorem finiteSignFlip_other {ι : Type*} (i j : ι) (hji : j ≠ i) (ε : ι → Bool) :
    finiteSignFlip i ε j = ε j := by
  classical
  simp only [finiteSignFlip, Equiv.piCongrRight_apply, Pi.map_apply, if_neg hji, Equiv.refl_apply]

/-- A signed linear combination indexed by a Boolean cube. -/
noncomputable def finiteSignSum {ι : Type*} [Fintype ι] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) (ε : ι → Bool) : E :=
  ∑ i, finiteSign (ε i) • v i

theorem finiteSignSum_map {ι : Type*} [Fintype ι] {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F) (v : ι → E) (ε : ι → Bool) :
    f (finiteSignSum v ε) = finiteSignSum (fun i => f (v i)) ε := by
  simp only [finiteSignSum, map_sum, map_smul]

/-- The average of an odd function under a permutation vanishes. -/
private theorem average_odd {Ω : Type*} [Fintype Ω] (σ : Equiv.Perm Ω)
    (u : Ω → ℝ) (neg : ∀ x, u (σ x) = -u x) : 𝔼 x, u x = 0 := by
  have h := Fintype.expect_equiv σ (fun x => -u x) u (fun x => (neg x).symm)
  rw [expect_neg_distrib] at h
  linarith

/-- Distinct coordinate signs on the Boolean cube are orthogonal. -/
theorem finiteSign_expect_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (𝔼 ε : ι → Bool, finiteSign (ε i) * finiteSign (ε j)) = if i = j then 1 else 0 := by
  split
  next h =>
    subst j
    simp only [← sq, finiteSign_sq, Fintype.expect_const]
  next h =>
    apply average_odd (finiteSignFlip j)
    intro ε
    rw [finiteSignFlip_other j i h, finiteSignFlip_same, finiteSign_not, mul_neg]

/-- A constant vector factors out of a scalar average. -/
theorem average_real_smul {Ω E : Type*} [Fintype Ω] [AddCommMonoid E]
    [Module ℝ E] [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℝ E] (g : Ω → ℝ) (x : E) :
    (𝔼 ω, g ω • x) = (𝔼 ω, g ω) • x := by
  rw [expect, expect, smul_assoc, sum_smul]

/-- Averaging the signs of an array keeps its diagonal, even for vector coefficients. -/
theorem sign_diagonal {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid E]
    [Module ℝ E] [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℝ E] (A : ι → ι → E) :
    (𝔼 ε : ι → Bool, ∑ i, ∑ j, (finiteSign (ε i) * finiteSign (ε j)) • A i j) =
      ∑ i, A i i := by
  simp only [expect_sum_comm, average_real_smul, finiteSign_expect_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [h.symm]
  · simp

/-- The second moment of a Rademacher sum equals its total squared coefficient norm. -/
theorem finiteSignSum_expect_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : ι → H) :
    (𝔼 ε : ι → Bool, ‖finiteSignSum v ε‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  have h := sign_diagonal (fun i j => inner ℝ (v i) (v j))
  simp only [real_inner_self_eq_norm_sq, smul_eq_mul] at h
  refine Eq.trans ?_ h
  apply expect_congr rfl
  intro ε _
  rw [← real_inner_self_eq_norm_sq]
  unfold finiteSignSum
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

/-! ## Scalar estimates -/

/-- Cauchy–Schwarz for finite second moments, expressed in square roots. -/
private theorem average_product {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    (𝔼 ω, f ω * g ω) ≤ Real.sqrt (𝔼 ω, f ω ^ 2) * Real.sqrt (𝔼 ω, g ω ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (expect_mul_sq_le_sq_mul_sq univ f g)

/-- Pass an affine pointwise majorant to the root mean square. -/
theorem sqrt_expect_sq_le_of_pointwise {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f g : Ω → ℝ) (c β : ℝ) (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω)
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hfg : ∀ ω, f ω ≤ c * g ω + β) :
    Real.sqrt (𝔼 ω, f ω ^ 2) ≤ c * Real.sqrt (𝔼 ω, g ω ^ 2) + β := by
  let R := Real.sqrt (𝔼 ω, f ω ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hfR : (𝔼 ω, f ω) ≤ R := by
    simpa [R, Fintype.expect_const] using average_product f (fun _ => 1)
  rcases hR.eq_or_lt with hz | hp
  · rw [← show 0 = Real.sqrt (𝔼 ω, f ω ^ 2) from hz]
    have nonnegative : 0 ≤ 𝔼 ω, g ω := expect_nonneg (fun ω _ => hg ω)
    have : (𝔼 ω, g ω) ≤ Real.sqrt (𝔼 ω, g ω ^ 2) := by
      simpa [Fintype.expect_const] using average_product g (fun _ => 1)
    exact add_nonneg (mul_nonneg hc (nonnegative.trans this)) hβ
  apply le_of_mul_le_mul_left _ hp
  change R * R ≤ R * _
  calc
    R * R = 𝔼 ω, f ω ^ 2 := Real.mul_self_sqrt (by positivity)
    _ ≤ 𝔼 ω, (c * (f ω * g ω) + β * f ω) := by
      refine expect_le_expect fun ω _ => ?_
      rw [sq, mul_left_comm c, mul_comm β, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hfg ω) (hf ω)
    _ ≤ c * (R * Real.sqrt (𝔼 ω, g ω ^ 2)) + β * R := by
      rw [expect_add_distrib, ← mul_expect, ← mul_expect]
      exact add_le_add (mul_le_mul_of_nonneg_left (average_product f g) hc)
        (mul_le_mul_of_nonneg_left hfR hβ)
    _ = _ := by ring

/-- Two pairwise overlaps each lose at most twice the error times the largest weight. -/
theorem highRelation_triple_overlap (a b c rho : ℝ) (hrho : 0 ≤ rho)
    (hab : (1 - 2 * rho) * max a b ≤ min a b)
    (hbc : (1 - 2 * rho) * max b c ≤ min b c) :
    (1 - 4 * rho) * max (max a b) c ≤ min a b + min b c - b := by
  let M := max (max a b) c
  have h₁ : max a b ≤ M := le_max_left _ _
  have h₂ : max b c ≤ M := max_le ((le_max_right a b).trans h₁) (le_max_right _ _)
  have cap : M ≤ max a b + max b c - b := by
    apply max_le
    · linarith only [le_max_left b c]
    · linarith only [le_max_right a b, le_max_right b c]
  change (1 - 4 * rho) * M ≤ _
  linarith only [cap, hab, hbc, mul_le_mul_of_nonneg_left h₁ hrho,
    mul_le_mul_of_nonneg_left h₂ hrho]

/-- Under the small error hypothesis, an error vector cannot be comparable to the main term. -/
theorem highRelation_low_product_impossible (rho M x y : ℝ) (hsmall : rho ≤ 1 / 1024)
    (hM : 0 < M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hmass : (1 - 4 * rho) * M ≤ x ^ 2) (herror : y ^ 2 ≤ 144 * rho * M)
    (hlow : (1 - rho) * x ≤ y) : False := by
  have h : x ≤ 2 * y := by linarith only [hlow, mul_le_mul_of_nonneg_right hsmall hx, hx]
  have sqBound := (sq_le_sq₀ hx (mul_nonneg (by norm_num) hy)).mpr h
  linarith only [sqBound, hmass, herror, mul_le_mul_of_nonneg_right hsmall hM.le, hM]

end MIPStar.Connes.MatrixKit
