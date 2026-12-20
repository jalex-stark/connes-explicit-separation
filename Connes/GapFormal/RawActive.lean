import Connes.GapFormal.RawRemote
import Connes.GapFormal.RawEdge

/-! costfirst.tex and costgrove.tex eq:largeractive. Single-branch active comparison. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}
  (M : Instruments F ι) (N : Instruments F κ)
  (d : Review s N f B) (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Sum the raw active inequalities before estimating the mixed term (eq:largeractive). -/
theorem all_active :
    loss ≤ gapCost v (S₁) (S₂) + (∑ a, moving v N d m.E a) +
      (∑ a, moving v N d m.U a)/2 + 2*err*√loss*fullD := by
  have g := sum_le_sum (s:=univ) fun a _ =>
    (d.screen ι a).active (weight v (m.U a)) (weight v (m.E a))
  simp only [sum_add_distrib,← Finset.sum_div, mul_assoc,← Finset.mul_sum] at g
  have p := sum_sqrt_mul_sqrt_le univ (miss_nn v N d m.E) (miss_nn v N d m.U)
  have k := p.trans (mul_le_mul_of_nonneg_left (active_transfer v M N d m) (sqrt_nonneg _))
  have l := mul_le_mul_of_nonneg_left k (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) err_pos.le)
  rw [← actual_bad v M N d m] at l ⊢
  have b := drift_bound v M N d m
  unfold miss moving driftSum at *
  linarith only [b,l,g]

/-- Total raw variation is nonnegative (eq:largeractive). -/
lemma move_nn (T : A → Op ι) : 0 ≤ ∑ a, moving v N d T a :=
  sum_nonneg fun _ _ => var_nn _ _
/-- Use the retained effect to pay for both raw stacks of variations (eq:largeractive). -/
theorem moved :
    (∑ a, moving v N d m.E a) + (∑ a, moving v N d m.U a)/2 ≤
      (√(2*pair v m.N V₂)+√(3/2)*tipEdge*fullD)^2 := by
  have a := moving_cost v N d m.E
  have b := moving_cost v N d m.U
  simp only [Player.gram_E,actual_bad] at a
  simp only [Player.gram_U,m.sumT] at b
  have p := Player.primary_pos (S₂)
  refine pack_two (move_nn ..) (move_nn ..) (pair_nn v m.good_pos p)
    (pair_nn v m.P_pos p) (by positivity) ?_ ?_ (retained_pair v M N m)
  · exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sqrt_nonneg _)) tipEdge_nn))
  · exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (active_transfer v M N d m) tipEdge_nn))
include d
/-- Obtain the raw active estimate in one orientation (eq:largeractive). -/
theorem one_active :
    √loss ≤ √(work v M N m) + tip*fullD := by
  refine act_root (bad_pos ..) (pair_nn v m.N_pos (Player.primary_pos _))
    (by positivity) (gap_nn v M N) ?_
  linarith only [all_active v M N d m,moved v M N d m]

/-- Combine the two orientations with a common feedback slope (eq:largeractive). -/
theorem active_both (a : Review s M f B) :
    (1-slope)*√(err₂ v m n) ≤
      √(2*e.rawP M N v) + slope*√(fail₂ v m n) := by
  have g := combine_two (work_nn v M N m) (work_nn (reverse v) N M n)
    (bad_pos ..) (bad_pos ..) (pair_nn v m.failure_pos zero_le_one)
    (pair_nn (reverse v) n.failure_pos zero_le_one) tip_nn
    (one_active v M N d m) (one_active (reverse v) N M a n)
  rw [active_split,flip_pair] at g
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left tip_cap _) (sqrt_nonneg _)).trans
    (g.trans (add_le_add (sqrt_le_sqrt (sub_le_self _
      (mul_nonneg (by norm_num) (vW_nn v M N m n))))
        (mul_le_mul_of_nonneg_right tip_cap (sqrt_nonneg _))))

#print axioms one_active
#print axioms active_both
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
