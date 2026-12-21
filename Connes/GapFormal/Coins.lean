import Connes.GapFormal.Games

/-! Dinur/paper/costrest.tex eq:inspect. Product coins with a weight at
one distinguished coordinate. The weights can depend on the complete
outcome. No independence of the corresponding answers is used. -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice
open Finset

/-- Boolean selection of the positions of a trial string. -/
abbrev Mask (n : ℕ) := Fin n → Bool

namespace Coin
variable {n : ℕ}

/-- Product mass of a mask under any pair of weights at each coordinate. -/
def mass (w : Fin n → Bool → ℝ) (b : Mask n) := ∏ i, w i (b i)

/-- The other factors in the product at a distinguished position. -/
def rest (d : Fin n → ℝ) (i : Fin n) := ∏ j ∈ univ.erase i, d j

/-- Sum product weights by multiplying the two-point totals. -/
theorem sum_mass (w : Fin n → Bool → ℝ) {d : Fin n → ℝ}
    (h : ∀ i, w i false + w i true = d i) : ∑ b, mass w b = ∏ i, d i := by
  rw [show (∑ b, mass w b) = ∏ i, ∑ t, w i t from (Fintype.prod_sum w).symm]
  exact prod_congr rfl fun i _ => by rw [Fintype.sum_bool,add_comm,h]

/-- Evaluate a function of one marked coin while integrating the remaining positions. -/
theorem mark (w : Fin n → Bool → ℝ) {d : Fin n → ℝ}
    (h : ∀ i, w i false + w i true = d i) (i : Fin n) (f : Bool → ℝ) :
    (∑ b, mass w b * f (b i)) = (w i false*f false+w i true*f true)*rest d i := by
  let v (j : Fin n) (t : Bool) := w j t * if j = i then f t else 1
  have e (b : Mask n) : mass w b * f (b i) = mass v b := by
    unfold mass v
    rw [prod_mul_distrib]
    simp
  simp_rw [e]
  rw [sum_mass v (d:=fun j => v j false + v j true) (fun _ => rfl),
    ← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [v]
  · apply prod_congr rfl
    intro j hj
    simp only [v,if_neg (mem_erase.mp hj).1,mul_one,h]

/-- Number of positive marks, with support bounded by n. -/
def count (b : Mask n) := (univ.filter fun i => b i = true).card

/-- The number of marked positions never exceeds the string length. -/
theorem count_le (b : Mask n) : count b ≤ n := by
  simpa only [Fintype.card_fin] using (univ.filter fun i => b i = true).card_le_univ

/-- Express the count as the sum of real indicator functions. -/
theorem count_eq (b : Mask n) :
    (count b : ℝ) = ∑ i, if b i then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

/-- Distribute the generating variable over the marked coordinates. -/
theorem generating (w : Fin n → Bool → ℝ) (q : ℝ) (b : Mask n) :
    mass w b * q^count b =
      mass (fun i t => w i t * if t then q else 1) b := by
  unfold mass count
  rw [prod_mul_distrib,← prod_filter,prod_const]

/-- Compute the count-weighted generating sum by marking one coordinate at a time. -/
theorem derivative (w : Fin n → Bool → ℝ) (q : ℝ) {d : Fin n → ℝ}
    (h : ∀ i, w i false + w i true*q = d i) :
    (∑ b, mass w b * q^count b * count b) = ∑ i, w i true*q*rest d i := by
  let v (i : Fin n) (t : Bool) := w i t * if t then q else 1
  have e (i : Fin n) : v i false + v i true = d i := by simpa [v] using h i
  simp_rw [generating,count_eq,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simpa only [v,Bool.false_eq_true,if_false,if_true,mul_zero,mul_one,zero_add] using
    mark v e i (fun t => if t then 1 else 0)

end Coin

end MIPStar.GapFormal.ScalePrice

/-! Two equivalent ways to count
failure. First mark active failures and weight each by q. Alternatively
mark inspected tests and retain just the masks on which all tests pass. -/
namespace MIPStar.GapFormal.ScalePrice.Coin
open Finset

section
set_option maxHeartbeats 900000

variable {n : ℕ} (a : Fin n → ℝ) (V : Fin n → Bool) (q : ℝ)

/-- Conditional failure at a visible outcome. Inactive tests pass. -/
def bad (i : Fin n) := if V i then 0 else a i

/-- Conditional law of the active-failure bit. -/
def failure (i : Fin n) (t : Bool) := if t then bad a V i else 1-bad a V i

/-- Probability of skipping inspection when the active probability is x. -/
def skip (q x : ℝ) := 1-x+q*x

/-- Under the second sampling, true means inspected. -/
def inspect (i : Fin n) (t : Bool) := if t then 1-skip q (a i) else skip q (a i)

/-- Conditional weight contributed by one coordinate and its inspection bit. -/
def kept (i : Fin n) (t : Bool) := if t && !V i then 0 else inspect a q i t

/-- The conditional pass factor at one coordinate. -/
def single (i : Fin n) := skip q (bad a V i)

/-- Conditional survival probability after all inspections. -/
def pass := ∏ i, single a V q i

/-- Count-weighted survival mass obtained by marking a skipped failure. -/
def loss := ∑ i, bad a V i*q*rest (single a V q) i

/-- Set of positions selected for inspection by a mask. -/
def inspected (b : Mask n) : Finset (Fin n) := {i | b i = true}

/-- The conditional active-failure probability lies in the unit interval. -/
lemma bad_bounds (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (i : Fin n) :
    bad a V i ∈ Set.Icc (0:ℝ) 1 := by
  unfold bad
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · exact h i

/-- The skip factor is a probability. -/
lemma skip_bounds {q x : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    skip q x ∈ Set.Icc (0:ℝ) 1 := by
  unfold skip
  exact ⟨add_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg hq.1 hx.1),
    by linarith only [mul_le_mul_of_nonneg_right hq.2 hx.1]⟩

/-- A positive skip parameter gives strictly positive skip mass. -/
lemma skip_pos {q x : ℝ} (hq : 0 < q) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < skip q x := by
  rcases hx.1.eq_or_lt with h|h
  · simp [skip,← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.2) (mul_pos hq h)

/-- Summing over both inspection choices gives the one-coordinate survival factor. -/
lemma kept_add (i : Fin n) : kept a V q i false + kept a V q i true = single a V q i := by
  cases e : V i <;> simp [kept,inspect,single,bad,e,skip]

/-- Failure masks have nonnegative product weights. -/
lemma nonnegative (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (b : Mask n) :
    0 ≤ mass (failure a V) b := by
  apply prod_nonneg
  intro i _
  unfold failure
  split
  · exact (bad_bounds a V h i).1
  · exact sub_nonneg.mpr (bad_bounds a V h i).2

/-- The failure-mask law has unit mass. -/
lemma normalize : ∑ b, mass (failure a V) b = 1 := by
  rw [sum_mass _ (d:=fun _ => 1)]
  · simp
  · intro i
    simp [failure]

/-- The inspection-mask law has unit mass. -/
lemma normalize_inspect : ∑ b, mass (inspect a q) b = 1 := by
  rw [sum_mass _ (d:=fun _ => 1)]
  · simp
  · intro i
    simp [inspect]

/-- The product survival probability lies between zero and one. -/
lemma pass_bounds (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    pass a V q ∈ Set.Icc (0:ℝ) 1 := by
  have e (i) := skip_bounds hq (bad_bounds a V h i)
  exact ⟨prod_nonneg fun i _ => (e i).1,
    prod_le_one (fun i _ => (e i).1) (fun i _ => (e i).2)⟩

/-- Failure-count generating function equals inspection survival. -/
theorem pass_failure :
    (∑ b, mass (failure a V) b*q^count b) = pass a V q := by
  simp_rw [generating]
  exact sum_mass _ fun i => by simp [failure,bad,single,skip,mul_comm q]

/-- The count-weighted generating function gives the marked failure mass. -/
theorem loss_failure :
    (∑ b, mass (failure a V) b*q^count b*count b) = loss a V q :=
  derivative (failure a V) q (d:=single a V q) (fun i => by
    simp [failure,single,skip,mul_comm q])

/-- Keep the original mask mass if all inspected positions pass and give zero mass otherwise. -/
theorem kept_mass (b : Mask n) :
    mass (kept a V q) b =
      if ∀ i ∈ inspected b, V i = true then mass (inspect a q) b else 0 := by
  split
  · rename_i h
    refine prod_congr rfl fun i _ => ?_
    cases e : b i with
    | false => simp [kept]
    | true => simp [kept,h i (by simp [inspected,e])]
  · rename_i h
    push Not at h
    obtain ⟨i,hi,hv⟩ := h
    have hb : b i = true := (mem_filter.mp hi).2
    exact prod_eq_zero (mem_univ i) (by simp [kept,hb,hv])

/-- Summing surviving inspection masks gives the product survival probability. -/
theorem pass_mask :
    (∑ b, mass (kept a V q) b) = pass a V q :=
  sum_mass _ (kept_add a V q)

end

/-! Integrate the skip coin at one
slot. On every outcome the actual tilted survival is no greater than the
tilted mass obtained by dropping the inspection at that coordinate. -/
set_option maxHeartbeats 800000

variable {n : ℕ} (a : Fin n → ℝ) (V : Fin n → Bool) {q : ℝ}

/-- Each inspection mask has nonnegative weight. -/
lemma inspect_nn (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (b : Mask n) : 0 ≤ mass (inspect a q) b := by
  apply prod_nonneg
  intro i _
  have e := skip_bounds hq (h i)
  unfold inspect
  split
  · exact sub_nonneg.mpr e.2
  · exact e.1

/-- At an uninspected position use an arbitrary signed linear payment. The conditional test on
all remaining positions is unaffected. -/
lemma marked_sum (k : Fin n → ℝ) (q : ℝ) :
    (∑ b, mass (kept a V q) b * ∑ i ∈ (inspected b)ᶜ, k i) =
    ∑ i, skip q (a i)*k i*rest (single a V q) i := by
  have he (b : Mask n) : (∑ i ∈ (inspected b)ᶜ, k i) =
      ∑ i, if b i then 0 else k i := by
    rw [show (inspected b)ᶜ = univ.filter (fun i => b i ≠ true) by ext i; simp [inspected],
      sum_filter]
    exact sum_congr rfl fun i _ => by cases b i <;> simp
  simp_rw [he,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simpa only [kept,inspect,Bool.false_and,Bool.false_eq_true,if_true,if_false,mul_zero,
    add_zero] using mark _ (kept_add a V q) i (fun t => if t then 0 else k i)

/-- Dropping one survival factor can only increase the product. -/
lemma drop_one (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (i : Fin n) :
    pass a V q ≤ rest (single a V q) i := by
  have e (i) := skip_bounds hq (bad_bounds a V h i)
  unfold pass rest
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_left (prod_nonneg fun j _ => (e j).1) (e i).2

/-- The entropy sum for the mask will fund the right side. The left side contains the tilt with
the *actual* survival and the derivative count. -/
theorem fund (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (w k : Fin n → ℝ) (t : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hk : ∀ i, skip q (a i)*k i = w i - t*(bad a V i*q)) :
    pass a V q * (∑ i, w i) - t*loss a V q ≤
      ∑ b, mass (kept a V q) b * ∑ i ∈ (inspected b)ᶜ, k i := by
  rw [marked_sum,loss,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [hk,sub_mul,mul_assoc t,mul_comm (pass _ _ _)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (drop_one a V h hq i) (hw i)) le_rfl

end MIPStar.GapFormal.ScalePrice.Coin
