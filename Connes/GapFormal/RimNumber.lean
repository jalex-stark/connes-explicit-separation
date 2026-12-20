import Connes.GapFormal.RimCount

/-! costpacked.tex. Exact hypergeometric tail for each fixed 54-subset. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

/-- Factorial formula for the binomial coefficient in the required range (sec:packed). -/
private def c (n k : ℕ) := Nat.factorial n / (Nat.factorial k * Nat.factorial (n-k))

/-- Accumulate the overlap counts starting at overlap 30 (sec:packed). -/
private def partialCount : ℕ → ℕ
  | 0 => 0
  | i+1 => partialCount i + c 54 (30+i) * c 242 (54-(30+i))

/-- Identify the accumulated count with the sum of binomial products (sec:packed). -/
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

/-- The pool of candidate subsets is nonempty (sec:packed). -/
lemma positive : 0 < pool.card := by
  rw [count]
  exact Nat.choose_pos (by decide)

/-- The hypergeometric tail leaves enough choices for the whole assignment (sec:packed). -/
lemma excluded {s : Places} (h : s ∈ pool) :
    200*476237004*(heavy s).card ≤ pool.card := by
  apply (Nat.mul_le_mul_left _ (heavy_le h)).trans
  rw [count,expand _ le_rfl,Nat.choose_eq_factorial_div_factorial (by decide : 54 ≤ 296)]
  exact (by decide +kernel : 200*476237004*partialCount 25 ≤ c 296 54)

/-- Recover the exact incidence count from its complement (sec:packed). -/
private lemma balance {n a b : ℕ} (k : a+b=n) (h : 296*b = 242*n) : 296*a=54*n := by omega

/-- Each label appears in the same fraction of the candidate subsets (sec:packed). -/
lemma marginal (i : Label) :
    296*(pool.filter (fun t => i ∈ t)).card = 54*pool.card := by
  have k := card_filter_add_card_filter_not (s:=pool) (fun t => i ∈ t)
  rw [avoid] at k
  have h : 296*Nat.choose 295 54 = 242*pool.card := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 54 ≤ 295),count,
      Nat.choose_eq_factorial_div_factorial (by decide : 54 ≤ 296)]
    exact (by decide +kernel : 296*c 295 54 = 242*c 296 54)
  exact balance k h

#print axioms excluded
#print axioms marginal
end MIPStar.GapFormal.ScalePrice.Incidence
