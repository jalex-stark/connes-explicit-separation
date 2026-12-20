import LeanMipstar.NPA.Algebra

/-!
# The certificate cone is Archimedean

* Closure properties of `sos` and `cone`: sums, nonnegative real multiples, conjugation
  `m ↦ q* m q`; the ideal of the relations is closed under `star`.
* `NPA.exists_bound`: for every `p` there is `N : ℝ` with `N • 1 - p* p ∈ cone`.
* `NPA.exists_orderUnit`: for every self-adjoint `s` there is `N` with `N • 1 + s ∈ cone`.
-/

open scoped ComplexConjugate

namespace MIPStar
namespace NPA

variable {X Y A B : Type}

section sos

theorem star_real_smul (c : ℝ) (p : Alg X Y A B) : star ((c : ℂ) • p) = (c : ℂ) • star p := by
  rw [star_smul, Complex.star_def, Complex.conj_ofReal]

theorem star_mul_mul_real_smul (c : ℝ) (hc : 0 ≤ c) (p P : Alg X Y A B) :
    (c : ℂ) • (star p * P * p) =
      star ((Real.sqrt c : ℂ) • p) * P * ((Real.sqrt c : ℂ) • p) := by
  rw [star_real_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

theorem mem_sos_star_mul (p : Alg X Y A B) : star p * p ∈ sos X Y A B :=
  AddSubmonoid.subset_closure (Or.inl (Or.inl ⟨p, rfl⟩))

theorem mem_sos_e (p : Alg X Y A B) (x : X) (a : A) : star p * e x a * p ∈ sos X Y A B :=
  AddSubmonoid.subset_closure (Or.inl (Or.inr ⟨(p, x, a), rfl⟩))

theorem mem_sos_f (p : Alg X Y A B) (y : Y) (b : B) : star p * f y b * p ∈ sos X Y A B :=
  AddSubmonoid.subset_closure (Or.inr ⟨(p, y, b), rfl⟩)

/-- A generator of `sos`: `star p * P * p` for `P = 1`, `e x a` or `f y b`. -/
theorem sosGens_iff {m : Alg X Y A B} : m ∈ sosGens X Y A B ↔
    ∃ p P, (P = 1 ∨ (∃ x a, P = e x a) ∨ (∃ y b, P = f y b)) ∧ m = star p * P * p := by
  constructor
  · rintro ((⟨p, rfl⟩ | ⟨⟨p, x, a⟩, rfl⟩) | ⟨⟨p, y, b⟩, rfl⟩)
    · exact ⟨p, 1, Or.inl rfl, by rw [mul_one]⟩
    · exact ⟨p, _, Or.inr (Or.inl ⟨x, a, rfl⟩), rfl⟩
    · exact ⟨p, _, Or.inr (Or.inr ⟨y, b, rfl⟩), rfl⟩
  · rintro ⟨p, P, (rfl | ⟨x, a, rfl⟩ | ⟨y, b, rfl⟩), rfl⟩
    · exact Or.inl (Or.inl ⟨p, by rw [mul_one]⟩)
    · exact Or.inl (Or.inr ⟨(p, x, a), rfl⟩)
    · exact Or.inr ⟨(p, y, b), rfl⟩

theorem sos_real_smul {c : ℝ} (hc : 0 ≤ c) {s : Alg X Y A B} (hs : s ∈ sos X Y A B) :
    (c : ℂ) • s ∈ sos X Y A B := by
  induction hs using AddSubmonoid.closure_induction with
  | mem m hm =>
    obtain ⟨p, P, hP, rfl⟩ := sosGens_iff.mp hm
    rw [star_mul_mul_real_smul c hc]
    exact AddSubmonoid.subset_closure (sosGens_iff.mpr ⟨_, P, hP, rfl⟩)
  | zero => rw [smul_zero]; exact zero_mem _
  | add s t _ _ hs ht => rw [smul_add]; exact add_mem hs ht

theorem sos_conj (q : Alg X Y A B) {s : Alg X Y A B} (hs : s ∈ sos X Y A B) :
    star q * s * q ∈ sos X Y A B := by
  induction hs using AddSubmonoid.closure_induction with
  | mem m hm =>
    obtain ⟨p, P, hP, rfl⟩ := sosGens_iff.mp hm
    have : star q * (star p * P * p) * q = star (p * q) * P * (p * q) := by
      rw [star_mul]; simp only [mul_assoc]
    rw [this]
    exact AddSubmonoid.subset_closure (sosGens_iff.mpr ⟨_, P, hP, rfl⟩)
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add s t _ _ hs ht => rw [mul_add, add_mul]; exact add_mem hs ht

end sos

variable [Fintype A] [Fintype B]

section ideal

theorem relIdeal_smul (c : ℂ) {i : Alg X Y A B} (hi : i ∈ relIdeal X Y A B) :
    c • i ∈ relIdeal X Y A B := by
  rw [show c • i = (c • 1) * i by rw [smul_mul_assoc, one_mul]]
  exact TwoSidedIdeal.mul_mem_left _ _ _ hi

theorem relIdeal_star {i : Alg X Y A B} (hi : i ∈ relIdeal X Y A B) :
    star i ∈ relIdeal X Y A B := by
  induction hi using TwoSidedIdeal.span_induction with
  | mem m hm =>
    rcases hm with (⟨x, rfl⟩ | ⟨y, rfl⟩) | ⟨⟨x, a, y, b⟩, rfl⟩
    · rw [star_sub, star_sum, star_one]; simp only [star_e]
      exact TwoSidedIdeal.subset_span (Or.inl (Or.inl ⟨x, rfl⟩))
    · rw [star_sub, star_sum, star_one]; simp only [star_f]
      exact TwoSidedIdeal.subset_span (Or.inl (Or.inr ⟨y, rfl⟩))
    · rw [star_sub, star_mul, star_mul, star_e, star_f, ← neg_sub]
      exact TwoSidedIdeal.neg_mem _ (TwoSidedIdeal.subset_span (Or.inr ⟨(x, a, y, b), rfl⟩))
  | zero => rw [star_zero]; exact TwoSidedIdeal.zero_mem _
  | add x y _ _ hx hy => rw [star_add]; exact TwoSidedIdeal.add_mem _ hx hy
  | neg x _ hx => rw [star_neg]; exact TwoSidedIdeal.neg_mem _ hx
  | left_absorb a x _ hx => rw [star_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hx
  | right_absorb a x _ hx => rw [star_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ hx

end ideal

section cone

theorem cone_add {m n : Alg X Y A B} (hm : m ∈ cone X Y A B) (hn : n ∈ cone X Y A B) :
    m + n ∈ cone X Y A B := by
  obtain ⟨s, hs, i, hi, rfl⟩ := hm
  obtain ⟨t, ht, j, hj, rfl⟩ := hn
  exact ⟨s + t, add_mem hs ht, i + j, TwoSidedIdeal.add_mem _ hi hj, by abel⟩

theorem cone_real_smul {c : ℝ} (hc : 0 ≤ c) {m : Alg X Y A B} (hm : m ∈ cone X Y A B) :
    (c : ℂ) • m ∈ cone X Y A B := by
  obtain ⟨s, hs, i, hi, rfl⟩ := hm
  exact ⟨_, sos_real_smul hc hs, _, relIdeal_smul _ hi, smul_add _ _ _⟩

theorem cone_conj (q : Alg X Y A B) {m : Alg X Y A B} (hm : m ∈ cone X Y A B) :
    star q * m * q ∈ cone X Y A B := by
  obtain ⟨s, hs, i, hi, rfl⟩ := hm
  exact ⟨_, sos_conj q hs, _, TwoSidedIdeal.mul_mem_right _ _ _
    (TwoSidedIdeal.mul_mem_left _ _ _ hi), by rw [mul_add, add_mul]⟩

theorem sos_subset_cone {s : Alg X Y A B} (hs : s ∈ sos X Y A B) : s ∈ cone X Y A B :=
  ⟨s, hs, 0, TwoSidedIdeal.zero_mem _, (add_zero s).symm⟩

theorem relIdeal_subset_cone {i : Alg X Y A B} (hi : i ∈ relIdeal X Y A B) :
    i ∈ cone X Y A B :=
  ⟨0, zero_mem _, i, hi, (zero_add i).symm⟩

theorem zero_mem_cone : (0 : Alg X Y A B) ∈ cone X Y A B := sos_subset_cone (zero_mem _)

theorem cone_add_relIdeal {m i : Alg X Y A B} (hm : m ∈ cone X Y A B)
    (hi : i ∈ relIdeal X Y A B) : m + i ∈ cone X Y A B :=
  cone_add hm (relIdeal_subset_cone hi)

theorem one_mem_cone : (1 : Alg X Y A B) ∈ cone X Y A B := by
  simpa using sos_subset_cone (mem_sos_star_mul (1 : Alg X Y A B))

theorem real_smul_one_mem_cone {c : ℝ} (hc : 0 ≤ c) :
    (c : ℂ) • (1 : Alg X Y A B) ∈ cone X Y A B :=
  cone_real_smul hc one_mem_cone

end cone

section bound

/-- `p` is bounded: `N • 1 - p* p ∈ cone` for some real `N`. -/
def IsBdd (p : Alg X Y A B) : Prop :=
  ∃ N : ℝ, (N : ℂ) • 1 - star p * p ∈ cone X Y A B

theorem IsBdd.nonneg {p : Alg X Y A B} (h : IsBdd p) :
    ∃ N : ℝ, 0 ≤ N ∧ (N : ℂ) • 1 - star p * p ∈ cone X Y A B := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max N 0, le_max_right _ _, ?_⟩
  have : ((max N 0 : ℝ) : ℂ) • (1 : Alg X Y A B) - star p * p =
      ((N : ℂ) • 1 - star p * p) + ((max N 0 - N : ℝ) : ℂ) • 1 := by
    rw [Complex.ofReal_sub, sub_smul]; abel
  rw [this]
  exact cone_add hN (real_smul_one_mem_cone (by linarith [le_max_left N 0]))

theorem isBdd_one : IsBdd (1 : Alg X Y A B) :=
  ⟨1, by simpa using zero_mem_cone⟩

theorem IsBdd.mul {p q : Alg X Y A B} (hp : IsBdd p) (hq : IsBdd q) : IsBdd (p * q) := by
  obtain ⟨N₁, h₁, hp⟩ := hp.nonneg
  obtain ⟨N₂, hN₂⟩ := hq
  refine ⟨N₁ * N₂, ?_⟩
  have : ((N₁ * N₂ : ℝ) : ℂ) • (1 : Alg X Y A B) - star (p * q) * (p * q) =
      star q * ((N₁ : ℂ) • 1 - star p * p) * q + (N₁ : ℂ) • ((N₂ : ℂ) • 1 - star q * q) := by
    simp only [star_mul, mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_one,
      one_mul, smul_smul, Complex.ofReal_mul, mul_assoc]
    abel
  rw [this]
  exact cone_add (cone_conj q hp) (cone_real_smul h₁ hN₂)

theorem IsBdd.add {p q : Alg X Y A B} (hp : IsBdd p) (hq : IsBdd q) : IsBdd (p + q) := by
  obtain ⟨N₁, hp⟩ := hp
  obtain ⟨N₂, hq⟩ := hq
  refine ⟨2 * N₁ + 2 * N₂, ?_⟩
  have : ((2 * N₁ + 2 * N₂ : ℝ) : ℂ) • (1 : Alg X Y A B) - star (p + q) * (p + q) =
      ((2 : ℝ) : ℂ) • ((N₁ : ℂ) • 1 - star p * p) + ((2 : ℝ) : ℂ) • ((N₂ : ℂ) • 1 - star q * q)
        + star (p - q) * (p - q) := by
    simp only [star_add, star_sub, mul_add, add_mul, mul_sub, sub_mul, smul_sub, smul_smul,
      Complex.ofReal_add, Complex.ofReal_mul, add_smul, Complex.ofReal_ofNat, two_smul]
    abel
  rw [this]
  exact cone_add (cone_add (cone_real_smul (by norm_num) hp) (cone_real_smul (by norm_num) hq))
    (sos_subset_cone (mem_sos_star_mul _))

theorem IsBdd.smul {p : Alg X Y A B} (hp : IsBdd p) (c : ℂ) : IsBdd (c • p) := by
  obtain ⟨N, hp⟩ := hp
  refine ⟨Complex.normSq c * N, ?_⟩
  have : ((Complex.normSq c * N : ℝ) : ℂ) • (1 : Alg X Y A B) - star (c • p) * (c • p) =
      ((Complex.normSq c : ℝ) : ℂ) • ((N : ℂ) • 1 - star p * p) := by
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, smul_smul,
      Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  rw [this]
  exact cone_real_smul (Complex.normSq_nonneg c) hp

/-- A self-adjoint generator `g` of a partition of unity modulo the relations is bounded. -/
theorem isBdd_of_partition {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → Alg X Y A B)
    (hsa : ∀ k, star (g k) = g k) (hsum : ∑ k, g k - 1 ∈ relIdeal X Y A B)
    (hpos : ∀ p k, star p * g k * p ∈ sos X Y A B) (k : ι) : IsBdd (g k) := by
  refine ⟨1, ?_⟩
  set u := g k
  set rest := ∑ k' ∈ Finset.univ.erase k, g k'
  have hsplit : (1 : Alg X Y A B) - u = rest - (∑ k, g k - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; abel
  -- `1 - u*u = (1-u)*(1-u) + 2 (u (1-u) u + (1-u) u (1-u))`
  have key : ((1 : ℝ) : ℂ) • (1 : Alg X Y A B) - star u * u =
      star (1 - u) * (1 - u) + (star (1 - u) * u * (1 - u) + star (1 - u) * u * (1 - u)) +
        (star u * rest * u + star u * rest * u) +
        (-(star u * (∑ k, g k - 1) * u) - star u * (∑ k, g k - 1) * u) := by
    have h2 : star u * rest * u = star u * (1 - u) * u + star u * (∑ k, g k - 1) * u := by
      rw [hsplit]; simp only [mul_sub, sub_mul]; abel
    rw [h2]
    simp only [hsa, u, star_sub, star_one, Complex.ofReal_one, one_smul, mul_sub, sub_mul,
      mul_one, one_mul, mul_assoc]
    abel
  rw [key]
  refine cone_add_relIdeal (cone_add (cone_add (sos_subset_cone (mem_sos_star_mul _))
    (sos_subset_cone (add_mem (hpos _ _) (hpos _ _)))) (sos_subset_cone ?_)) ?_
  · have : star u * rest * u ∈ sos X Y A B := by
      simp only [rest, Finset.mul_sum, Finset.sum_mul]
      exact sum_mem fun k' _ => hpos _ _
    exact add_mem this this
  · have hI := TwoSidedIdeal.mul_mem_right _ _ u (TwoSidedIdeal.mul_mem_left _ (star u) _ hsum)
    exact TwoSidedIdeal.sub_mem _ (TwoSidedIdeal.neg_mem _ hI) hI

theorem isBdd_e (x : X) (a : A) : IsBdd (e x a : Alg X Y A B) := by
  classical
  refine isBdd_of_partition (fun a => (e x a : Alg X Y A B)) (fun a => star_e x a) ?_
    (fun p a => mem_sos_e p x a) a
  exact TwoSidedIdeal.subset_span (Or.inl (Or.inl ⟨x, rfl⟩))

theorem isBdd_f (y : Y) (b : B) : IsBdd (f y b : Alg X Y A B) := by
  classical
  refine isBdd_of_partition (fun b => (f y b : Alg X Y A B)) (fun b => star_f y b) ?_
    (fun p b => mem_sos_f p y b) b
  exact TwoSidedIdeal.subset_span (Or.inl (Or.inr ⟨y, rfl⟩))

theorem isBdd_word (w : FreeMonoid (Gen X Y A B)) :
    IsBdd (MonoidAlgebra.of ℂ _ w : Alg X Y A B) := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one]; exact isBdd_one
  | mul_of g w ih =>
    rw [map_mul]
    refine IsBdd.mul ?_ ih
    cases g with
    | e x a => exact isBdd_e x a
    | f y b => exact isBdd_f y b

/-- **The cone is Archimedean.** Every element `p` satisfies `N • 1 - p* p ∈ cone` for some
real `N`. -/
theorem exists_bound (p : Alg X Y A B) : ∃ N : ℝ, (N : ℂ) • 1 - star p * p ∈ cone X Y A B := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simpa using zero_mem_cone⟩
  | add p q hp hq => exact IsBdd.add hp hq
  | single w c =>
    have : (MonoidAlgebra.single w c : Alg X Y A B) = c • MonoidAlgebra.of ℂ _ w := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact (isBdd_word w).smul c

/-- **`1` is an order unit.** For every self-adjoint `s` there is `N` with `N • 1 + s ∈ cone`
and `N • 1 - s ∈ cone`. -/
theorem exists_orderUnit {s : Alg X Y A B} (hs : star s = s) :
    ∃ N : ℝ, (N : ℂ) • 1 + s ∈ cone X Y A B ∧ (N : ℂ) • 1 - s ∈ cone X Y A B := by
  obtain ⟨N, hN⟩ := exists_bound s
  refine ⟨(N + 1) / 2, ?_, ?_⟩
  · have : (((N + 1) / 2 : ℝ) : ℂ) • (1 : Alg X Y A B) + s =
        ((1 / 2 : ℝ) : ℂ) • (((N : ℂ) • 1 - star s * s) + star (1 + s) * (1 + s)) := by
      rw [star_add, star_one, hs]
      simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_sub, smul_smul]
      push_cast
      module
    rw [this]
    exact cone_real_smul (by norm_num) (cone_add hN (sos_subset_cone (mem_sos_star_mul _)))
  · have : (((N + 1) / 2 : ℝ) : ℂ) • (1 : Alg X Y A B) - s =
        ((1 / 2 : ℝ) : ℂ) • (((N : ℂ) • 1 - star s * s) + star (1 - s) * (1 - s)) := by
      rw [star_sub, star_one, hs]
      simp only [mul_sub, sub_mul, one_mul, mul_one, smul_add, smul_sub, smul_smul]
      push_cast
      module
    rw [this]
    exact cone_real_smul (by norm_num) (cone_add hN (sos_subset_cone (mem_sos_star_mul _)))

end bound

end NPA
end MIPStar
