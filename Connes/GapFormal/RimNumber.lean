import Mathlib.Analysis.Complex.ExponentialBounds
import Connes.GapFormal.ChallengeLaw

/-! Dinur/paper/costpacked.tex sec:packed, two short random lists.
Uniform random linear maps kill each nonzero vector with probability
the reciprocal of the number of outputs. -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Lists
open Signal Wire Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section

/-- A surjective linear map carries the uniform law to the uniform law. -/
lemma push {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (f : A → B) (h : ∀ x y, f (x+y) = f x+f y)
    (e : Function.Surjective f) (u : B → ℝ) :
    (Draw.uniform A).E (fun x => u (f x)) = (Draw.uniform B).E u := by
  have m (a : B) : (Draw.uniform A).E (fun x => u (f x+a)) =
      (Draw.uniform A).E (fun x => u (f x)) := by
    obtain ⟨b,rfl⟩ := e a
    simp_rw [← h]
    exact uniform_equiv (Equiv.addRight b) (fun x => u (f x))
  calc
    _ = (Draw.uniform B).E (fun a => (Draw.uniform A).E (fun x => u (f x+a))) := by
      simp only [m,Draw.const]
    _ = _ := by
      rw [Draw.flip]
      exact (Draw.cong _ fun x => uniform_equiv (Equiv.addLeft (f x)) u).trans (Draw.const ..)

variable (K : Type) {V U : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [Fintype U] [Fintype (V →ₗ[K] U)]

/-- A uniform linear map takes any fixed nonzero input to a uniform output. -/
theorem uniform {x : V} (hx : x ≠ 0) (u : U → ℝ) :
    (Draw.uniform (V →ₗ[K] U)).E (fun g => u (g x)) = (Draw.uniform U).E u := by
  refine push (fun g : V →ₗ[K] U => g x) (fun _ _ => rfl) ?_ u
  intro b
  obtain ⟨f,h⟩ := Projective.exists_dual_eq_one K hx
  exact ⟨f.smulRight b,by simp [h]⟩

variable (U) [DecidableEq U]
/-- A uniform linear map kills a nonzero vector with probability reciprocal to the output size. -/
lemma hit {x : V} (hx : x ≠ 0) :
    (Draw.uniform (V →ₗ[K] U)).E (fun g => if g x = 0 then 1 else 0) =
      (Fintype.card U : ℝ)⁻¹ := by
  rw [uniform K hx (fun z : U => if z = 0 then 1 else 0)]
  simp [Draw.E,Draw.uniform]

/-- Compute the exponential contribution of one zero image. -/
lemma factor {x : V} (hx : x ≠ 0) :
    (Draw.uniform (V →ₗ[K] U)).E (fun g => if g x = 0 then 2 else 1) =
      1+(Fintype.card U : ℝ)⁻¹ := by
  rw [← hit K U hx,← (Draw.uniform (V →ₗ[K] U)).const 1,← Draw.add]
  exact Draw.cong _ fun g => by split <;> norm_num [Draw.const]

end

/-! Dinur/paper/costpacked.tex, the exponential moment. Write the
length as 2Tr to avoid fractional exponents in the Markov estimate (sec:packed). -/
section

/-- Uniformly sampling a whole list factors the expected product over its indices. -/
lemma independent (I : Type) {A : Type} [Fintype I] [Fintype A] [Nonempty A]
    (f : A → ℝ) :
    (Draw.uniform (I → A)).E (fun z => ∏ i, f (z i)) = ((Draw.uniform A).E f)^Fintype.card I := by
  have e : ∑ z : I → A, ∏ i, f (z i) = (∑ x, f x)^Fintype.card I := by
    simpa only [prod_const,card_univ] using (Fintype.prod_sum (fun _ : I => f)).symm
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,e,Fintype.card_fun,Nat.cast_pow,← inv_pow,
    mul_pow]

/-- Estimate the list moment by eight to the r using the exponential bound. -/
lemma exponential {T r : ℕ} (ht : 0 < T) (hr : 0 < r) :
    (1+(T:ℝ)⁻¹)^(2*T*r) < (8:ℝ)^r := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have k : (1+(T:ℝ)⁻¹)^(2*T) < (8:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity)
      (show 1+(T:ℝ)⁻¹ ≤ Real.exp (T:ℝ)⁻¹ by
        rw [add_comm]
        exact Real.add_one_le_exp _) _).trans_lt ?_
    rw [← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_inv_cancel₀ h.ne',
      ← Nat.cast_ofNat (n:=2),Real.exp_nat_mul]
    nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1]
  rw [pow_mul]
  exact pow_lt_pow_left₀ k (by positivity) hr.ne'

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (p : A → Prop) [DecidablePred p]

/-- Number of entries of the sampled list satisfying the indicated predicate. -/
def count (v : I → A) := #{i | p (v i)}

omit [Fintype A] [Nonempty A] in
/-- Write two to the hit count as the product of the single-entry factors. -/
lemma produce (v : I → A) :
    (2:ℝ)^count p v = ∏ i, if p (v i) then 2 else 1 := by
  rw [← prod_filter,prod_const]
  rfl

/-- The exponential moment of the zero count is below eight to the r. -/
theorem moment {T r : ℕ} (ht : 0 < T) (hr : 0 < r) (m : Fintype.card I = 2*T*r)
    (hf : (Draw.uniform A).E (fun x => if p x then 2 else 1) = 1+(T:ℝ)⁻¹) :
    (Draw.uniform (I → A)).E (fun v => 2^count p v) < 8^r := by
  simp_rw [produce]
  rw [independent I (fun x => if p x then 2 else 1),hf,m]
  exact exponential ht hr

end

/-! Dinur/paper/costpacked.tex. A single choice of the list works
for all pairs. Linearity allows a union bound over differences. -/
section
variable {I : Type} [Fintype I] {K V U : Type} [Field K]
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup U] [Module K U] [Fintype U] [DecidableEq U]

section

/-- Select a sample satisfying the simultaneous exponential bounds over all inputs (sec:packed). -/
lemma select {Y A : Type} [Fintype Y] [Fintype A] [Nonempty A]
    (p : Draw Y) (f : Y → A → ℝ) {r : ℕ}
    (h : ∀ y x, 0 ≤ f y x) (b : ∀ x, p.E (fun y => f y x) < 8^r)
    (n : Fintype.card A ≤ 2^r) : ∃ y, ∀ x, f y x < 2^(4*r) := by
  have h₁ : p.E (fun y => ∑ x, f y x) < (2:ℝ)^(4*r) := by
    rw [Draw.sum]
    refine lt_of_lt_of_le (sum_lt_sum (s:=univ) (fun x _ => (b x).le)
      ⟨Classical.arbitrary _,mem_univ _,b _⟩) ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (show (Fintype.card A:ℝ) ≤ 2^r by exact_mod_cast n) (by positivity)).trans_eq ?_
    rw [← mul_pow,pow_mul,show (2:ℝ)*8 = 2^4 by norm_num]
  by_contra! h₂
  apply h₁.not_ge
  conv_lhs => rw [← p.const (2^(4*r))]
  refine p.mono fun y => ?_
  obtain ⟨x,hx⟩ := h₂ y
  exact hx.trans (single_le_sum (fun j _ => h y j) (mem_univ x))

variable (K V U I) [Fintype (V →ₗ[K] U)]
/-- Choose one list for which each nonzero vector is killed fewer than four r times (sec:packed). -/
theorem exists_list {r : ℕ} (hr : 0 < r)
    (m : Fintype.card I = 2*Fintype.card U*r) (n : Fintype.card V ≤ 2^r) :
    ∃ v : I → V →ₗ[K] U, ∀ x : V, x ≠ 0 → count (fun g => g x = 0) v < 4*r := by
  let f := fun (v : I → V →ₗ[K] U) (x : V) =>
    if x = 0 then (0:ℝ) else 2^count (fun g : V →ₗ[K] U => g x = 0) v
  let p := Draw.uniform (I → V →ₗ[K] U)
  have hf (v x) : 0 ≤ f v x := by unfold f; split <;> positivity
  have hm (x : V) : p.E (fun v => f v x) < 8^r := by
    by_cases h : x = 0
    · simp only [f,if_pos h,Draw.const]
      positivity
    simp only [f,if_neg h]
    exact moment _ (Fintype.card_pos (α:=U)) hr m (factor K U h)
  obtain ⟨v,h⟩ := select p f hf hm n
  refine ⟨v,fun x hx => ?_⟩
  have e := h x
  rw [show f v x = _ from if_neg hx] at e
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp e

end

/-! The collision guarantee is simultaneous
over distinct input pairs. The receiver may rename all output letters (sec:packed). -/

/-- Convert the hit count into a uniform fraction at most twice the baseline probability. -/
lemma rate {T r : ℕ} (ht : 0 < T) (m : Fintype.card I = 2*T*r)
    [Nonempty I] (p : I → Prop) [DecidablePred p] (h : #{i | p i} < 4*r) :
    (Draw.uniform I).E (fun i => if p i then 1 else 0) ≤ 2/(T:ℝ) := by
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [inv_mul_le_iff₀ (by positivity),m,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans (show (↑(#{i | p i}) : ℝ) ≤ 4*r by exact_mod_cast h.le) ?_
  have : 0 < (T:ℝ) := by exact_mod_cast ht
  exact le_of_eq (by field_simp; ring)

variable (K V U I) [Nonempty I]

/-- Choose a short linear list with one collision guarantee for every pair of distinct inputs. -/
theorem short {r : ℕ} (hr : 0 < r)
    (m : Fintype.card I = 2*Fintype.card U*r) (n : Fintype.card V ≤ 2^r) :
    ∃ v : I → V →ₗ[K] U, HS.Collision (Draw.uniform I) (fun i x => v i x) (2/Fintype.card U) := by
  letI := Fintype.ofInjective (fun f : V →ₗ[K] U => (f : V → U)) DFunLike.coe_injective
  obtain ⟨v,hv⟩ := exists_list I K V U hr m n
  refine ⟨v,fun x y h => rate Fintype.card_pos m (fun i => v i x = v i y) ?_⟩
  simpa only [count,map_sub,sub_eq_zero] using hv (x-y) (sub_ne_zero.mpr h)

/-- Renaming the outputs injectively preserves a collision bound. -/
lemma rename {V J A B : Type} [Fintype J] [DecidableEq A] [DecidableEq B]
    {p : Draw J} {v : J → V → A} {s : ℝ} (h : HS.Collision p v s) {e : A → B}
    (k : Function.Injective e) : HS.Collision p (fun j x => e (v j x)) s := by
  intro x y hxy
  simpa only [k.eq_iff] using h x y hxy

end

/-! Dinur/paper/costpacked.tex sec:packed, 86-bit linear weights
and 21-bit prefix hashes. Repetitions in both indexed lists are allowed. -/

/-- Number of storage cells in one cubic record. -/
abbrev cells := 1006273041740595200
/-- Index of a cell of the record. -/
abbrev Cell := Fin cells
/-- A cell together with one of the seven comparison rows. -/
abbrev Row := Cell × Fin 7
/-- Array of all seven field discrepancies per cell. -/
abbrev Rows (F : Type) := Row → F
/-- Nine-dimensional binary output space for the report hash. -/
abbrev Binary := Fin 9 → ZMod 2

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (q : Fintype.card F = 2^18)
include q

omit [Field F] [DecidableEq F] in
/-- Bound the cardinality of discrepancy arrays to justify the short list length. -/
lemma row_dimension : Fintype.card (Rows F) ≤ 2^(2^67) := by
  simp only [Rows,Row,Cell,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,q,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

/-- Choose the 86-bit list of field-linear discrepancy weights. -/
theorem weights : ∃ m : Weight → Rows F →ₗ[F] F,
    HS.Collision (Draw.uniform Weight) (fun i x => m i x) (2/262144) := by
  have h : Fintype.card Weight = 2*Fintype.card F*2^67 := by
    rw [q,Fintype.card_fin]
    decide
  obtain ⟨m,hm⟩ := short Weight F (Rows F) F (by decide) h (row_dimension F q)
  rw [q,show (↑(2^18:ℕ) : ℝ) = 262144 by norm_num] at hm
  exact ⟨m,hm⟩

set_option exponentiation.threshold 2048 in
omit [DecidableEq F] in
/-- Choose the 21-bit list of report hashes with nine-bit outputs. -/
theorem hashes [CharP F 2] : ∃ m : Index → Report F → Nine,
    HS.Collision (Draw.uniform Index) m W.collision := by
  letI := ZMod.algebra F 2
  have u : Fintype.card Binary = 512 := by
    simp only [Binary,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    decide
  have h : Fintype.card Index = 2*Fintype.card Binary*2^11 := by
    rw [u,Fintype.card_fin]
    decide
  have k : Fintype.card (Report F) ≤ 2^(2^11) := by
    simp only [Report,Fintype.card_fun,Fintype.card_fin,q,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  obtain ⟨m,hm⟩ := short Index (ZMod 2) (Report F) Binary (by decide) h k
  let e : Binary ≃ Nine := Fintype.equivOfCardEq (by rw [u,Fintype.card_fin])
  refine ⟨fun i x => e (m i x),?_⟩
  rw [u,show (2:ℝ)/↑(512:ℕ) = W.collision by norm_num [W.collision]] at hm
  exact rename hm e.injective

end MIPStar.GapFormal.ScalePrice.Lists

/-! costpacked.tex, sec:packed. Excluding overly large intersections. -/
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

/-- Ambient set of 296 labels. -/
abbrev Label := Fin 296
/-- Index type of a 54-element diagonal. -/
abbrev Diag := Fin 54
/-- Index type for the required family of diagonals. -/
abbrev Index := Fin 476237004
/-- A subset of the ambient label set. -/
abbrev Places := Finset Label

/-- All possible assignments of slots to an index. -/
def pool : Finset Places := powersetCard 54 univ
/-- Candidate subsets sharing more than 29 elements with a given subset. -/
def heavy (s : Places) := pool.filter fun t => 29 < (s ∩ t).card

/-- The candidate pool consists of exactly the 54-element subsets. -/
lemma mem_pool (t : Places) : t ∈ pool ↔ t.card = 54 := by
  simp [pool]

/-- Count all candidate subsets. -/
lemma count : pool.card = Nat.choose 296 54 := by
  rw [pool,card_powersetCard,card_univ,Fintype.card_fin]

/-- Count candidate subsets avoiding one specified label. -/
lemma avoid (i : Label) :
    (pool.filter (fun t => i ∉ t)).card = Nat.choose 295 54 := by
  have h : pool.filter (fun t => i ∉ t) = powersetCard 54 (univ.erase i) := by
    ext t
    rw [mem_filter,mem_pool,mem_powersetCard,subset_erase]
    simp [and_comm]
  rw [h,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

/-- Class of candidates with a prescribed intersection size. -/
def part (s : Places) (i : ℕ) := pool.filter fun t => (s ∩ t).card = i

/-- Bound one class by choosing the common and remaining elements separately. -/
lemma part_count {s : Places} (hs : s ∈ pool) (i : ℕ) :
    (part s i).card ≤ Nat.choose 54 i * Nat.choose 242 (54-i) := by
  have h : (part s i).card ≤ ((powersetCard i s) ×ˢ (powersetCard (54-i) sᶜ)).card := by
    apply card_le_card_of_injOn (fun t => (s ∩ t,t \ s))
    · intro t ht
      change t ∈ part s i at ht
      change (s ∩ t,t \ s) ∈ (_ ×ˢ _ : Finset (Places × Places))
      obtain ⟨ht,hi⟩ := mem_filter.mp ht
      have eq := card_sdiff_add_card_inter t s
      rw [inter_comm t,hi,(mem_pool t).mp ht] at eq
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,hi⟩,
        mem_powersetCard.mpr ⟨fun j hj => mem_compl.mpr (mem_sdiff.mp hj).2,
          show (t \ s).card = 54-i by omega⟩⟩
    · intro a _ b _ he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      ext j
      have e₁ := Finset.ext_iff.mp h₁ j
      have e₂ := Finset.ext_iff.mp h₂ j
      simp only [mem_inter,mem_sdiff] at e₁ e₂
      by_cases hk : j ∈ s
      · simpa only [hk,true_and] using e₁
      · simpa only [hk,and_true,not_false_eq_true] using e₂
  rw [card_product,card_powersetCard,card_powersetCard,card_compl,Fintype.card_fin,
    (mem_pool _).mp hs] at h
  exact h

/-- Sum the intersection counts from 30 through 54. -/
lemma heavy_le {s : Places} (hs : s ∈ pool) :
    (heavy s).card ≤ ∑ i ∈ range 25, Nat.choose 54 (30+i)*Nat.choose 242 (54-(30+i)) := by
  have h : heavy s ⊆ (range 25).biUnion (fun i => part s (30+i)) := by
    intro t ht
    obtain ⟨ht,k⟩ := mem_filter.mp ht
    have a := card_le_card (inter_subset_left (s₁:=s) (s₂:=t))
    rw [(mem_pool _).mp hs] at a
    exact mem_biUnion.mpr ⟨(s ∩ t).card-30,mem_range.mpr (by omega),
      mem_filter.mpr ⟨ht,by omega⟩⟩
  exact (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => part_count hs _))

/-! costpacked.tex. Exact hypergeometric tail for each fixed 54-subset (sec:packed). -/

/-- Factorial formula for the binomial coefficient in the required range. -/
private def c (n k : ℕ) := Nat.factorial n / (Nat.factorial k * Nat.factorial (n-k))

/-- Accumulate the overlap counts starting at overlap 30. -/
private def partialCount : ℕ → ℕ
  | 0 => 0
  | i+1 => partialCount i + c 54 (30+i) * c 242 (54-(30+i))

/-- Identify the accumulated count with the sum of binomial products. -/
private lemma expand (n : ℕ) (h : n ≤ 25) :
    (∑ i ∈ range n, Nat.choose 54 (30+i) * Nat.choose 242 (54-(30+i))) = partialCount n := by
  induction n with
  | zero => rw [partialCount,range_zero,sum_empty]
  | succ n ih =>
    rw [sum_range_succ,ih (by omega),partialCount,
      Nat.choose_eq_factorial_div_factorial (by omega : 30+n ≤ 54),
      Nat.choose_eq_factorial_div_factorial (by omega : 54-(30+n) ≤ 242)]
    rfl

set_option maxRecDepth 1500

/-- The pool of candidate subsets is nonempty. -/
lemma positive : 0 < pool.card := by
  rw [count]
  exact Nat.choose_pos (by decide)

/-- The hypergeometric tail leaves enough choices for the whole assignment. -/
lemma excluded {s : Places} (h : s ∈ pool) :
    200*476237004*(heavy s).card ≤ pool.card := by
  apply (Nat.mul_le_mul_left _ (heavy_le h)).trans
  rw [count,expand _ le_rfl,Nat.choose_eq_factorial_div_factorial (by decide : 54 ≤ 296)]
  exact (by decide +kernel : 200*476237004*partialCount 25 ≤ c 296 54)

/-- Recover the exact incidence count from its complement. -/
private lemma balance {n a b : ℕ} (k : a+b=n) (h : 296*b = 242*n) : 296*a=54*n := by omega

/-- Each label appears in the same fraction of the candidate subsets. -/
lemma marginal (i : Label) :
    296*(pool.filter (fun t => i ∈ t)).card = 54*pool.card := by
  have k := card_filter_add_card_filter_not (s:=pool) (fun t => i ∈ t)
  rw [avoid] at k
  have h : 296*Nat.choose 295 54 = 242*pool.card := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 54 ≤ 295),count,
      Nat.choose_eq_factorial_div_factorial (by decide : 54 ≤ 296)]
    exact (by decide +kernel : 296*c 295 54 = 242*c 296 54)
  exact balance k h

end MIPStar.GapFormal.ScalePrice.Incidence
