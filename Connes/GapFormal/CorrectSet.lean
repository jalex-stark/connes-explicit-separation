import Connes.GapFormal.CorrectTruncate

/-! costdirections.tex. Contraction and selection on a concrete finite set. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Correction
open Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss


variable (f : FunctionOn F) (S : Finset F)

/-- Mean directional error on a chosen set (sec:directions). -/
def error := avg S (err f)
/-- Expected remaining error after one correction from the same set (sec:directions). -/
def after := avg S (fun i => error (improve f i) S)

/-- Mean directional error is nonnegative (sec:directions). -/
lemma error_nn : 0 ≤ error f S := avg_nn S (err_nn f)

/-- Select a first correction with remaining error at most its average (sec:directions). -/
lemma choose_first (s : S.Nonempty) : ∃ i ∈ S, error (improve f i) S ≤ after f S :=
  exists_le_avg s _

/-- Select a correction controlling both current movement and remaining error (sec:directions). -/
lemma choose_next (s : S.Nonempty) :
    ∃ i ∈ S, err f i + 15*error (improve f i) S ≤ error f S + 15*after f S := by
  have k := exists_le_avg s (fun i => err f i + 15*error (improve f i) S)
  have j : avg S (fun i => err f i + 15*error (improve f i) S) =
      error f S + 15*after f S := by
    unfold after error avg
    simp only [sum_add_distrib,← Finset.mul_sum]
    ring
  rwa [j] at k

/-- Apply the averaged plane contraction to a concrete set of slopes (sec:directions). -/
theorem contract [CharP F 2] (q : Fintype.card F = 2^18) (s : S.Nonempty)
    {t : ℝ} (p : 0 ≤ t) (h : ∀ i ∈ S, err f i ≤ Plane.cutoff-t) :
    after f S * ((#S:ℝ)*t^2) ≤ 17*(error f S*(1-error f S)) := by
  letI : Nonempty S := s.to_subtype
  have k := ordered_contract f (fun i : S => i.val) q Subtype.val_injective p
    (fun i => h _ i.prop)
  rw [Fintype.card_coe,div_mul_eq_mul_div,le_div_iff₀ (real_size s)] at k
  simp only [after,error,avg_eq]
  rw [mul_comm (#S:ℝ),← mul_assoc]
  exact k

#print axioms choose_next
#print axioms contract
end MIPStar.GapFormal.ScalePrice.Correction
