import Connes.GapFormal.WideSet

/-! costdirections.tex. One fixed truncation suffices for the raw line distribution. -/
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
open Correction (avg_nn avg_sum avg_eq exists_le_avg avg_univ avg_zero trim trim_size
  trim_mean trim_sub trim_le real_size ordered)
local notation "R" => (Fintype.card (V F) : ℝ)
open Correction (reserve reserve_start reserve_next)

variable (f g h : FunctionOn F)

/-- Uniform discrepancy of two raw point functions (sec:directions). -/
def distance := apart (Pts) f g

/-- The discrepancy is nonnegative (sec:directions). -/
lemma distance_nn : 0 ≤ distance f g := (Pts).nn fun _ => miss_nn _ _

/-- The discrepancy satisfies the triangle inequality (sec:directions). -/
lemma distance_tri : distance f h ≤ distance f g + distance g h := by
  unfold distance apart
  rw [← Draw.add]
  exact (Pts).mono fun _ => miss_tri _ _ _

/-- Bound the distance after a correction by its error and the earlier distance (sec:directions). -/
lemma moving (s : V F) : distance f (improve g s) ≤ distance f g + err g s :=
  distance_tri f g (improve g s)

/-- The reserve retains at least 1.3 percent of directions (sec:directions). -/
lemma reserved {K e : ℝ} (k : 4/100*R ≤ K) (p : 0 ≤ e) : 13/1000*R ≤ reserve K e := by
  unfold reserve
  have a : 0 ≤ R := by positivity
  linarith only [a,k,mul_nonneg (show 0 ≤ K by linarith only [a,k]) p]

/-- Choose the initial direction subset and correction from the average error bound
(sec:directions). -/
theorem first_move (q : Fintype.card F = 2^18)
    (h : (Pts).E (err f) < 172/1000) :
    ∃ (S : Finset (V F)) (s : V F), 4/100*R ≤ #S ∧ err f s ≤ Two.cutoff ∧
      error (improve f s) S ≤ 373/10000 := by
  let T := trim univ (err f) (18/100)
  have k := trim_size (z:=18/100) univ_nonempty (err_nn f)
  rw [card_univ,avg_univ] at k
  have a : 0 ≤ R := by positivity
  have l : 4/100*R ≤ #T := by
    unfold T
    linarith only [k,a,mul_le_mul_of_nonneg_left h.le a]
  have n := dense (by norm_num : (0:ℝ) < 4/100) l
  have e : error f T ≤ (Pts).E (err f) := by rw [← avg_univ]; exact trim_mean n
  have w (i) (hi : i ∈ T) : err f i ≤ Two.cutoff-26/1000 := by
    rw [show Two.cutoff-26/1000 = 18/100 by norm_num [Two.cutoff]]
    exact trim_le hi
  have j := contract f T q (by norm_num) l (by norm_num) w
  obtain ⟨s,hs,d⟩ := choose_first f T n
  refine ⟨T,s,l,(w s hs).trans (sub_le_self _ (by norm_num)),?_⟩
  linarith only [sq_nonneg (error f T),e,h,j,d]

#print axioms first_move
end MIPStar.GapFormal.ScalePrice.Wide
