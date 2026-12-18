module

public import Support.ProjectionOrder

/-! # Orthogonal families of projections -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

private theorem projection_finset_sum {α : Type*} (S : Finset α) (F : α → Matrix ι ι ℂ)
    (hf : ∀ i ∈ S, IsStarProjection (F i))
    (ho : (S : Set α).Pairwise (fun i j ↦ F i * F j = 0)) :
    IsStarProjection (∑ i ∈ S, F i) := by
  have h := matrixProjection_sum (fun i : S ↦ F i.val) (fun i ↦ hf _ i.property)
    (fun i j hij ↦ ho i.property j.property (fun h ↦ hij (Subtype.ext h)))
  simpa only [Finset.univ_eq_attach, Finset.sum_attach] using h

private theorem projection_trace_le_one {d : ℕ} {P : CMatrix d} (hp : IsStarProjection P) :
    (normalizedTrace P).re ≤ 1 := by
  rw [matrixProjection_trace_eq_rank hp]
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd : (0 : ℝ) < d), one_mul]
  exact_mod_cast P.rank_le_width

noncomputable def matrixProjectionCompletion (E : μ → Matrix ι ι ℂ) : Option μ → Matrix ι ι ℂ
  | none => 1 - ∑ i, E i
  | some i => E i

@[simp] theorem matrixProjectionCompletion_none
    {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (E : μ → Matrix ι ι ℂ) :
    matrixProjectionCompletion E none = 1 - ∑ i, E i := rfl

@[simp] theorem matrixProjectionCompletion_some
    {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (E : μ → Matrix ι ι ℂ) (i : μ) :
    matrixProjectionCompletion E (some i) = E i := rfl

theorem matrixProjectionCompletion_isStarProjection
    {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (E : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (i : Option μ) : IsStarProjection (matrixProjectionCompletion E i) := by
  cases i with
  | none => exact (matrixProjection_sum E hE horth).one_sub
  | some i => exact hE i

theorem matrixProjectionCompletion_orthogonal (E : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0)) :
    Pairwise (fun i j => matrixProjectionCompletion E i * matrixProjectionCompletion E j = 0) := by
  have hs := matrixProjection_sum E hE horth
  have hi (i : μ) : E i ≤ ∑ j, E j := single_le_sum (f := E) (fun j _ ↦ (hE j).nonneg) (mem_univ i)
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · rename_i j
    rw [matrixProjectionCompletion_none, matrixProjectionCompletion_some, sub_mul, one_mul,
      (projection_le_iff_mul_eq_right (hE j) hs).mp (hi j), sub_self]
  · rename_i i
    rw [matrixProjectionCompletion_some, matrixProjectionCompletion_none, mul_sub, mul_one,
      (projection_le_iff_mul_eq_left (hE i) hs).mp (hi i), sub_self]
  · exact horth (fun h ↦ hij (congrArg some h))

theorem matrixProjectionCompletion_sum (E : μ → Matrix ι ι ℂ) :
    ∑ i, matrixProjectionCompletion E i = 1 := by
  rw [Fintype.sum_option, matrixProjectionCompletion_none]
  simp only [matrixProjectionCompletion_some, sub_add_cancel]

theorem matrixOrthogonalSum_complement_orthogonal
    {μ : Type*} [Fintype μ] [DecidableEq μ]
    {d : Nat} (P : μ → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (horth : Pairwise (fun i j => P i * P j = 0))
    {Q : CMatrix d} (hQ : IsStarProjection Q) (hle : Q ≤ 1 - ∑ i, P i) :
    ∀ i, P i * Q = 0 := by
  intro i
  have hs := matrixProjection_sum P hP horth
  have hi : P i ≤ ∑ j, P j := single_le_sum (f := P) (fun j _ ↦ (hP j).nonneg) (mem_univ i)
  exact matrixProjection_subprojections_orthogonal (hP i) hQ hs hs.one_sub hi hle hs.mul_one_sub_self

/-- Maximize the rank of the sum. This uses a finite set of attainable ranks
even when the set of allowed projections is infinite. -/
theorem exists_matrixMaximalOrthogonalFamily {d : Nat} (B : CMatrix d → Prop)
    (hB : ∀ P, B P → IsStarProjection P ∧ P ≠ 0) :
    ∃ s : Finset (CMatrix d),
      (∀ P ∈ s, B P) ∧
      (s : Set (CMatrix d)).Pairwise (fun P Q => P * Q = 0) ∧
      ∀ Q, B Q → ¬(∀ P ∈ s, P * Q = 0) := by
  classical
  let Good (s : Finset (CMatrix d)) := (∀ P ∈ s, B P) ∧
    (s : Set (CMatrix d)).Pairwise (fun P Q => P * Q = 0)
  let score (s : Finset (CMatrix d)) : Fin (d + 1) :=
    ⟨(∑ P ∈ s, P).rank, Nat.lt_succ_of_le (Matrix.rank_le_width _)⟩
  let T := score '' {s | Good s}
  have ht : T.Nonempty := ⟨_, ∅, by simp [Good], rfl⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hmax⟩ := Set.exists_max_image T id (Set.toFinite T) ht
  have proj (t) (h : Good t) : IsStarProjection (∑ P ∈ t, P) :=
    projection_finset_sum t id (fun P hP ↦ (hB P (h.1 P hP)).1) h.2
  refine ⟨s, hs.1, hs.2, ?_⟩
  intro Q hq ho
  obtain ⟨hQ, hn⟩ := hB Q hq
  have hnot : Q ∉ s := fun h ↦ hn (hQ.isIdempotentElem.eq.symm.trans (ho Q h))
  have hnew : Good (insert Q s) := by
    refine ⟨fun P hp ↦ (mem_insert.mp hp).elim (fun he ↦ he.symm ▸ hq) (hs.1 P), ?_⟩
    rw [coe_insert]
    refine hs.2.insert fun P hp _ ↦ ⟨?_, ho P hp⟩
    simpa only [star_mul, (hB P (hs.1 P hp)).1.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq,
      star_zero] using congrArg star (ho P hp)
  have hle : (∑ P ∈ s, P) ≤ ∑ P ∈ insert Q s, P := by
    rw [sum_insert hnot]
    exact le_add_of_nonneg_left hQ.nonneg
  have hr : (∑ P ∈ insert Q s, P).rank ≤ (∑ P ∈ s, P).rank :=
    hmax _ ⟨insert Q s, hnew, rfl⟩
  have h := matrixProjection_eq_of_le_rank_eq (proj s hs) (proj _ hnew) hle
    (le_antisymm (matrixSubprojection_rank_le (proj s hs) (proj _ hnew) hle) hr)
  rw [sum_insert hnot] at h
  exact hn (add_right_cancel (h.symm.trans (zero_add _).symm))

theorem exists_matrixProjection_excluding_two {d : Nat} (B C : CMatrix d → Prop)
    (hB : ∀ P, B P → IsStarProjection P ∧ P ≠ 0)
    (hC : ∀ P, C P → IsStarProjection P ∧ P ≠ 0)
    (b c : ℝ)
    (hBt : ∀ s : Finset (CMatrix d), (∀ P ∈ s, B P) →
      (s : Set (CMatrix d)).Pairwise (fun P Q => P * Q = 0) →
      (∑ P ∈ s, (normalizedTrace P).re) ≤ b)
    (hCt : ∀ s : Finset (CMatrix d), (∀ P ∈ s, C P) →
      (s : Set (CMatrix d)).Pairwise (fun P Q => P * Q = 0) →
      (∑ P ∈ s, (normalizedTrace P).re) ≤ c) :
    ∃ R : CMatrix d, IsStarProjection R ∧
      (normalizedTrace (1 - R)).re ≤ b + c ∧
      (normalizedTrace (1 - R)).re ≤ 1 ∧
      ∀ P, IsStarProjection P → P ≤ R → ¬B P ∧ ¬C P := by
  classical
  obtain ⟨s, hs, ho, hmax⟩ := exists_matrixMaximalOrthogonalFamily (fun P ↦ B P ∨ C P)
    (fun P h ↦ h.elim (hB P) (hC P))
  have hp (P) (h : P ∈ s) := ((hs _ h).elim (hB P) (hC P)).1
  have hsum := projection_finset_sum s id hp ho
  change IsStarProjection (∑ P ∈ s, P) at hsum
  refine ⟨_, hsum.one_sub, ?_, ?_, ?_⟩
  · rw [sub_sub_cancel, normalizedTrace_sum, Complex.re_sum,
      ← Finset.sum_filter_add_sum_filter_not s B]
    exact add_le_add (hBt _ (fun P h ↦ (mem_filter.mp h).2)
      (ho.mono (filter_subset B s))) (hCt _ (fun P h ↦
        (hs P (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2)
      (ho.mono (filter_subset _ s)))
  · rw [sub_sub_cancel]
    exact projection_trace_le_one hsum
  · intro P hP hle
    apply not_or.mp
    intro hb
    apply hmax P hb
    intro Q hq
    exact matrixProjection_subprojections_orthogonal (hp Q hq) hP hsum hsum.one_sub
      (single_le_sum (f := id) (fun R hr ↦ (hp R hr).nonneg) hq) hle hsum.mul_one_sub_self

noncomputable def matrixRetainedBlockProjection {d : Nat} (E : μ → CMatrix d) (S : Finset μ) :
    CMatrix d := 1 - ∑ i ∈ S, E i

theorem matrixRetainedBlockProjection_isStarProjection
    {μ : Type*} [Fintype μ] [DecidableEq μ]
    {d : Nat} (E : μ → CMatrix d) (S : Finset μ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0)) :
    IsStarProjection (matrixRetainedBlockProjection E S) :=
  (projection_finset_sum S E (fun i _ ↦ hE i) (fun _ _ _ _ h ↦ horth h)).one_sub

theorem matrixRetainedBlockProjection_trace
    {μ : Type*} [Fintype μ] [DecidableEq μ]
    {d : Nat} (E : μ → CMatrix d) (S : Finset μ) :
    (normalizedTrace (1 - matrixRetainedBlockProjection E S)).re =
      ∑ i ∈ S, (normalizedTrace (E i)).re := by
  rw [matrixRetainedBlockProjection, sub_sub_cancel, normalizedTrace_sum, Complex.re_sum]

theorem matrixRetainedBlockProjection_sum {d : Nat} (E : μ → CMatrix d) (S : Finset μ)
    (hsum : ∑ i, E i = 1) :
    matrixRetainedBlockProjection E S = ∑ i ∈ univ \ S, E i := by
  rw [matrixRetainedBlockProjection, ← hsum, sum_sdiff_eq_sub (subset_univ S)]

theorem matrixSubprojection_sum_trace_loss
    {μ : Type*} [Fintype μ] [DecidableEq μ]
    {d : Nat} (E q : μ → CMatrix d)
    (hE : ∀ i, IsStarProjection (E i)) (hq : ∀ i, IsStarProjection (q i))
    (horth : Pairwise (fun i j => E i * E j = 0)) (hle : ∀ i, q i ≤ E i)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (hmass : ∀ i, (1 - epsilon) * (normalizedTrace (E i)).re ≤ (normalizedTrace (q i)).re) :
    IsStarProjection (∑ i, q i) ∧ (∑ i, q i) ≤ (∑ i, E i) ∧
      (normalizedTrace (1 - ∑ i, q i)).re ≤ (normalizedTrace (1 - ∑ i, E i)).re + epsilon := by
  have ho : Pairwise (fun i j ↦ q i * q j = 0) := fun i j hij ↦
    matrixProjection_subprojections_orthogonal (hq i) (hq j) (hE i) (hE j)
      (hle i) (hle j) (horth hij)
  refine ⟨matrixProjection_sum q hq ho, sum_le_sum (fun i _ ↦ hle i), ?_⟩
  have h := sum_le_sum (s := univ) (fun i _ ↦ hmass i)
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Complex.re_sum,
    ← normalizedTrace_sum, ← normalizedTrace_sum] at h
  simp only [normalizedTrace_sub, Complex.sub_re]
  linarith [mul_le_mul_of_nonneg_left (projection_trace_le_one (matrixProjection_sum E hE horth)) hepsilon]

end MIPStar.Connes.MatrixKit
