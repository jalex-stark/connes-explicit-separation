import Connes.GapFormal.Coins

/-! Dinur/paper/costrest.tex eq:inspect. Two equivalent ways to count
failure. First mark active failures and weight each by q. Alternatively
mark inspected tests and retain just the masks on which all tests pass. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Coin
open Finset
set_option maxHeartbeats 900000

variable {n : ℕ} (a : Fin n → ℝ) (V : Fin n → Bool) (q : ℝ)

/-- Conditional failure at a visible outcome. Inactive tests pass (eq:inspect). -/
def bad (i : Fin n) := if V i then 0 else a i

/-- Conditional law of the active-failure bit (eq:inspect). -/
def failure (i : Fin n) (t : Bool) := if t then bad a V i else 1-bad a V i

/-- Probability of skipping inspection when the active probability is x (eq:inspect). -/
def skip (q x : ℝ) := 1-x+q*x

/-- Under the second sampling, true means inspected (eq:inspect). -/
def inspect (i : Fin n) (t : Bool) := if t then 1-skip q (a i) else skip q (a i)

/-- Conditional weight contributed by one coordinate and its inspection bit (eq:inspect). -/
def kept (i : Fin n) (t : Bool) := if t && !V i then 0 else inspect a q i t

/-- The conditional pass factor at one coordinate (eq:inspect). -/
def single (i : Fin n) := skip q (bad a V i)

/-- Conditional survival probability after all inspections (eq:inspect). -/
def pass := ∏ i, single a V q i

/-- Count-weighted survival mass obtained by marking a skipped failure (eq:inspect). -/
def loss := ∑ i, bad a V i*q*rest (single a V q) i

/-- Set of positions selected for inspection by a mask (eq:inspect). -/
def inspected (b : Mask n) : Finset (Fin n) := {i | b i = true}

/-- The conditional active-failure probability lies in the unit interval (eq:inspect). -/
lemma bad_bounds (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (i : Fin n) :
    bad a V i ∈ Set.Icc (0:ℝ) 1 := by
  unfold bad
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · exact h i

/-- The skip factor is a probability (eq:inspect). -/
lemma skip_bounds {q x : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    skip q x ∈ Set.Icc (0:ℝ) 1 := by
  unfold skip
  exact ⟨add_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg hq.1 hx.1),
    by linarith only [mul_le_mul_of_nonneg_right hq.2 hx.1]⟩

/-- A positive skip parameter gives strictly positive skip mass (eq:inspect). -/
lemma skip_pos {q x : ℝ} (hq : 0 < q) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < skip q x := by
  rcases hx.1.eq_or_lt with h|h
  · simp [skip,← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.2) (mul_pos hq h)

/-- Summing over both inspection choices gives the one-coordinate survival factor (eq:inspect). -/
lemma kept_add (i : Fin n) : kept a V q i false + kept a V q i true = single a V q i := by
  cases e : V i <;> simp [kept,inspect,single,bad,e,skip]

/-- Failure masks have nonnegative product weights (eq:inspect). -/
lemma nonnegative (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (b : Mask n) :
    0 ≤ mass (failure a V) b := by
  apply prod_nonneg
  intro i _
  unfold failure
  split
  · exact (bad_bounds a V h i).1
  · exact sub_nonneg.mpr (bad_bounds a V h i).2

/-- The failure-mask law has unit mass (eq:inspect). -/
lemma normalize : ∑ b, mass (failure a V) b = 1 := by
  rw [sum_mass _ (d:=fun _ => 1)]
  · simp
  · intro i
    simp [failure]

/-- The inspection-mask law has unit mass (eq:inspect). -/
lemma normalize_inspect : ∑ b, mass (inspect a q) b = 1 := by
  rw [sum_mass _ (d:=fun _ => 1)]
  · simp
  · intro i
    simp [inspect]

/-- The product survival probability lies between zero and one (eq:inspect). -/
lemma pass_bounds (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    pass a V q ∈ Set.Icc (0:ℝ) 1 := by
  have e (i) := skip_bounds hq (bad_bounds a V h i)
  exact ⟨prod_nonneg fun i _ => (e i).1,
    prod_le_one (fun i _ => (e i).1) (fun i _ => (e i).2)⟩

/-- Failure-count generating function equals inspection survival (eq:inspect). -/
theorem pass_failure :
    (∑ b, mass (failure a V) b*q^count b) = pass a V q := by
  simp_rw [generating]
  exact sum_mass _ fun i => by simp [failure,bad,single,skip,mul_comm q]

/-- The count-weighted generating function gives the marked failure mass (eq:inspect). -/
theorem loss_failure :
    (∑ b, mass (failure a V) b*q^count b*count b) = loss a V q :=
  derivative (failure a V) q (d:=single a V q) (fun i => by
    simp [failure,single,skip,mul_comm q])

/-- Keep the original mask mass if all inspected positions pass and give zero mass otherwise
(eq:inspect). -/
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

/-- Summing surviving inspection masks gives the product survival probability (eq:inspect). -/
theorem pass_mask :
    (∑ b, mass (kept a V q) b) = pass a V q :=
  sum_mass _ (kept_add a V q)

#print axioms pass_failure
#print axioms loss_failure
#print axioms kept_mass
#print axioms pass_mask
end MIPStar.GapFormal.ScalePrice.Coin
