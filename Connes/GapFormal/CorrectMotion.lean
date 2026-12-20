import Connes.GapFormal.CorrectRates

/-! costdirections.tex. Movement and cardinality accounting. -/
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


variable (f g h : FunctionOn F)

/-- Uniform Hamming distance between two point functions (sec:directions). -/
def distance := apart (Pts) f g

/-- The uniform distance is nonnegative (sec:directions). -/
lemma distance_nn : 0 ≤ distance f g := (Pts).nn fun _ => miss_nn _ _

/-- Uniform distance satisfies the triangle inequality (sec:directions). -/
lemma distance_tri : distance f h ≤ distance f g + distance g h := by
  unfold distance apart
  rw [← Draw.add]
  exact (Pts).mono fun _ => miss_tri _ _ _

/-- Charge the movement of a single step to its directional error (sec:directions). -/
lemma moving (s : F) : distance f (improve g s) ≤ distance f g + err g s :=
  distance_tri f g (improve g s)

/-- Required number of retained directions as a function of remaining error (sec:directions). -/
def reserve (K : ℝ) (e : ℝ) := K*(34/100+50/3*e)

/-- The reserve keeps at least 4456 directions (sec:directions). -/
lemma reserved {K e : ℝ} (k : 13108 ≤ K) (p : 0 ≤ e) : 4456 ≤ reserve K e := by
  unfold reserve
  linarith only [k,mul_nonneg (show 0 ≤ K by linarith only [k]) p]

/-- The initial direction budget covers the reserve (sec:directions). -/
lemma reserve_start {K e : ℝ} (k : 0 ≤ K) (p : e ≤ 373/10000) :
    reserve K e ≤ K := by
  unfold reserve
  linarith only [k,mul_le_mul_of_nonneg_left p k]

/-- The next smaller reserve fits after trimming (sec:directions). -/
lemma reserve_next {K e s t : ℝ} (h : reserve K e ≤ s) (i : s ≤ K)
    (p : 0 ≤ e) (j : (s-t)*(1/10) ≤ s*e) :
    reserve K (2/5*e) ≤ t := by
  unfold reserve at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_right i p,j]

#print axioms reserve_next
#print axioms moving
end MIPStar.GapFormal.ScalePrice.Correction
