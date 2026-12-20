import Connes.GapFormal.OrientationRms

/-! Dinur/paper/costgrove.tex eq:largeractive, first alternative.
The useful squared input is twice the P loss minus twice v_W. -/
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

/-- Discrepancy plus twice the retained pairing with opposite variance (eq:largeractive). -/
def work := gapCost v (S₁) (S₂) + 2*pair v m.N V₂

/-- Mean residual pairing with opposite variance (eq:largeractive). -/
def vW := (pair v m.W V₂ + pair v V₁ n.W)/2

/-- Point discrepancy is nonnegative (eq:largeractive). -/
lemma gap_nn : 0 ≤ gapCost v (S₁) (S₂) := ip_pos (meanGap_pos _ _) _
/-- The retained variance budget is nonnegative (eq:largeractive). -/
lemma work_nn : 0 ≤ work v M N m := by
  exact add_nonneg (gap_nn ..) (mul_nonneg (by norm_num)
    (pair_nn v m.N_pos (Player.primary_pos _)))

/-- The mean residual pairing is nonnegative (eq:largeractive). -/
lemma vW_nn : 0 ≤ vW v M N m n :=
  div_nonneg (add_nonneg (pair_nn v m.W_pos (Player.primary_pos _))
    (pair_nn v (Player.primary_pos _) n.W_pos)) (by norm_num)

/-- Express the averaged budget as twice the point loss minus the residual term
(eq:largeractive). -/
lemma active_split :
    (work v M N m + work (reverse v) N M n)/2 = 2*e.rawP M N v - 2*vW v M N m n := by
  have a := discrepancy v e M N
  have b := discrepancy (reverse v) e N M
  rw [turnP,show reverse (reverse v) = v from rfl] at b
  have l : inputV v (S₁) = pair v V₁ 1 := (left_form v V₁).symm
  have r : inputV (reverse v) (S₂) = pair v 1 V₂ := (right_form v V₂).symm
  rw [l,r] at a b
  rw [work,work,vW,Player.W,Player.W,pair_sub_l,pair_sub_r,flip_pair]
  linarith only [a,b]

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q d

/-- Active estimate for one orientation (eq:largeractive). -/
theorem one_active :
    √loss ≤ √(work v M N m) + cutoffB*fullD := by
  refine square_active (bad_pos ..) (pair_nn v m.N_pos (Player.primary_pos _))
    (by positivity) (gap_nn v M N) ?_
  linarith only [all_active v d M N m,moved v d M N m q]

/-- Active estimate after combining both player orientations (eq:largeractive). -/
theorem larger_active :
    (1-cutoffB)*√(err₂ v m n) ≤
      √(2*e.rawP M N v-2*vW v M N m n) + cutoffB*√(fail₂ v m n) := by
  have g := combine_two (work_nn v M N m) (work_nn (reverse v) N M n)
    (bad_pos ..) (bad_pos ..) (pair_nn v m.failure_pos zero_le_one)
    (pair_nn (reverse v) n.failure_pos zero_le_one) B_nn
    (one_active v d M N m q) (one_active (reverse v) d N M n q)
  rw [active_split,flip_pair] at g
  exact g

#print axioms active_split
#print axioms larger_active
end Grove
end MIPStar.GapFormal.ScalePrice
