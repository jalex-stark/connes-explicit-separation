import Connes.GapFormal.CompleteActive

/-! Dinur/paper/costgrove.tex eq:largeractive. Sum the label
inequality before using Cauchy and keeping S+P/2 in the price. -/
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

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)


open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "U₀" => (fun a => weight v (m.U a))
local notation "E₁" => (fun a => weight v (m.E a))

local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Sum the active inequalities over labels before using Cauchy–Schwarz (eq:largeractive). -/
theorem all_active :
    loss ≤ gapCost v (S₁) (S₂) + (∑ a, moving v d N m.E a) +
      (∑ a, moving v d N m.U a)/2 + 2*h*√loss*fullD := by
  have g := sum_le_sum (s:=univ) fun a _ =>
    (d.screen ι N a).active (weight v (m.U a)) (weight v (m.E a))
  simp only [sum_add_distrib,← Finset.sum_div, mul_assoc,← Finset.mul_sum] at g
  have p := sum_sqrt_mul_sqrt_le univ (miss_nn v d N m.E) (miss_nn v d N m.U)
  have k := p.trans (mul_le_mul_of_nonneg_left (transfer v d M N m) (sqrt_nonneg _))
  have l := mul_le_mul_of_nonneg_left k (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h_pos.le)
  rw [← actual_bad v d M N m] at l ⊢
  have b := drift_bound v d M N m
  unfold miss moving driftSum at *
  linarith only [b,l,g]

/-- Total variation over labels is nonnegative (eq:largeractive). -/
lemma move_nn (T : A → Op ι) : 0 ≤ ∑ a, moving v d N T a :=
  sum_nonneg fun _ _ => var_nn _ _

/-- The retained effect pays for success and half the total label effect (eq:largeractive). -/
lemma retained_pair :
    51/100*(pair v m.P V₂/2 + pair v m.good V₂) ≤ pair v m.N V₂ := by
  have p := pair_le_l v m.retained (Player.primary_pos (S₂))
  rw [pair_smul_l,pair_add_left,pair_smul_l] at p
  linarith only [p]

/-- Bound the two stacked variations using the retained pairing (eq:largeractive). -/
theorem moved [CharP F 2] (q : Fintype.card F = 2^18) :
    (∑ a, moving v d N m.E a) + (∑ a, moving v d N m.U a)/2 ≤
      (√(2*pair v m.N V₂)+√(3/2)*edge*fullD)^2 := by
  have a := moving_cost v d N q m.E
  have b := moving_cost v d N q m.U
  simp only [Player.gram_E,actual_bad] at a
  simp only [Player.gram_U,m.sumT] at b
  have p := Player.primary_pos (S₂)
  refine stacked (move_nn ..) (move_nn ..) (pair_nn v m.good_pos p)
    (pair_nn v m.P_pos p) (by positivity) ?_ ?_ (retained_pair v M N m)
  · exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sqrt_nonneg _)) edge_nn))
  · exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (transfer v d M N m) edge_nn))

#print axioms all_active
#print axioms moved
end Grove
end MIPStar.GapFormal.ScalePrice
