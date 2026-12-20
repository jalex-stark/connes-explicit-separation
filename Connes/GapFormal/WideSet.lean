import Connes.GapFormal.WideMix

/-! costdirections.tex. Cost of restricting the distribution of directions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Correction (avg_eq exists_le_avg avg_univ avg_zero trim trim_size
  trim_mean trim_sub trim_le real_size ordered)
local notation "R" => (Fintype.card (V F) : ℝ)

/-- A set of directions of positive density is nonempty (sec:directions). -/
lemma dense {S : Finset (V F)} {b : ℝ} (p : 0 < b) (a : b*R ≤ #S) :
    S.Nonempty := by
  have k : 0 < (#S:ℝ) := lt_of_lt_of_le (by positivity) a
  exact card_pos.mp (by exact_mod_cast k)

/-- Pass from the restricted average to the full average paying for density (sec:directions). -/
lemma restrict {S : Finset (V F)} {b : ℝ} (s : S.Nonempty) (k : b*R ≤ #S)
    (g : V F → ℝ) (a : ∀ i, 0 ≤ g i) : b*Correction.avg S g ≤ (Pts).E g := by
  apply le_of_mul_le_mul_left _ (show 0 < R by positivity)
  rw [← mul_assoc,mul_comm _ b,← avg_univ,← card_univ (α:=V F),Correction.avg_sum univ_nonempty]
  refine (mul_le_mul_of_nonneg_right k (Correction.avg_nn S a)).trans ?_
  rw [Correction.avg_sum s]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => a i)

variable (f : FunctionOn F) (S : Finset (V F))

/-- Mean raw error on a subset of directions (sec:directions). -/
def error := Correction.avg S (err f)
/-- Expected remaining error after a correction in the subset (sec:directions). -/
def after := Correction.avg S (fun i => error (improve f i) S)

/-- The restricted mean error is nonnegative (sec:directions). -/
lemma error_nn : 0 ≤ error f S := Correction.avg_nn S (err_nn f)

/-- Choose a correction with remaining error no larger than its average (sec:directions). -/
lemma choose_first (s : S.Nonempty) : ∃ i ∈ S, error (improve f i) S ≤ after f S :=
  exists_le_avg s _

/-- Choose a correction controlling both movement and subsequent error (sec:directions). -/
lemma choose_next (s : S.Nonempty) :
    ∃ i ∈ S, err f i + 15*error (improve f i) S ≤ error f S + 15*after f S := by
  have k := exists_le_avg s (fun i => err f i + 15*error (improve f i) S)
  have j : Correction.avg S (fun i => err f i + 15*error (improve f i) S) =
      error f S + 15*after f S := by
    unfold after error Correction.avg
    simp only [sum_add_distrib,← Finset.mul_sum]
    ring
  rwa [j] at k

/-- The expected remaining error is nonnegative (sec:directions). -/
lemma after_nn : 0 ≤ after f S := Correction.avg_nn S (fun i => error_nn (improve f i) S)

/-- Obtain contraction after restricting the direction law to a dense subset (sec:directions). -/
theorem contract (q : Fintype.card F = 2^18) {b t : ℝ} (pos : 0 < b) (k : b*R ≤ #S)
    (p : 0 ≤ t) (h : ∀ i ∈ S, err f i ≤ Two.cutoff-t) :
    after f S * (b*262144*t^2) ≤ error f S*(1-error f S) := by
  have s := dense pos k
  letI : Nonempty S := s.to_subtype
  let D := Draw.uniform S
  have n : after f S*t^2 ≤ D.E (fun i => Correction.avg S (lineVar (lossAt f i.val))) := by
    simp only [after,error,avg_eq]
    exact ordered D (fun i j => err (improve f i.val) j.val)
      (fun i j => lineVar (lossAt f i.val) j.val) (t^2)
      (fun i j => pair_bound q f _ _ p (h _ i.prop) (h _ j.prop))
  have m := D.mono fun i => restrict s k (lineVar (lossAt f i.val))
    (fun _ => (Pts).nn fun _ => sq_nonneg _)
  simp only [full q,err_var,Draw.scale] at m
  have a := (mul_le_mul_of_nonneg_left n pos.le).trans m
  have y := sub_nonneg.mp (variance_pos D (fun i => err f i.val))
  have u : error f S = D.E (fun i => err f i.val) := avg_eq _ _
  simp only [show ∀ x : ℝ, x*(1-x) = x-x^2 by intro x; ring,Draw.sub] at a
  rw [u]
  linarith only [a,y]

#print axioms contract
end MIPStar.GapFormal.ScalePrice.Wide
