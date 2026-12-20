import Connes.GapFormal.ResidualDensity

/-! Dinur/paper/costbatch.tex eq:mr and costweighted.tex eq:finalbatch.
Decrease both marginals before separating the survival charges. -/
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
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))

open Fee Hash

/-- Weighting by the opposite residual can only reduce the average variance (eq:mr). -/
lemma vW_le : vW v M N m n ≤ vBar v e M N := by
  have a := pair_le_l v m.W_le (Player.primary_pos (S₂))
  have b := pair_le_r v (Player.primary_pos (S₁)) n.W_le
  have l : inputV v (S₁) = pair v V₁ 1 := (left_form v V₁).symm
  have r : inputV (reverse v) (S₂) = pair v 1 V₂ := (right_form v V₂).symm
  rw [vBar,l,r,vW]
  linarith only [a,b]

/-- Recover the residual variance term from the two reduced states (eq:mr). -/
theorem input_average :
    (tr (V₁*residual v n) + tr (V₂*residual (reverse v) m))/2 = vW v M N m n := by
  rw [residual,residual,weighted_trace,weighted_trace,flip_pair,vW,add_comm]

/-- Evaluate an operator on the propagated residual state (eq:mr). -/
def post (X : Op ι) := tr (X*tau (S₁) (residual v n))

/-- Bound propagated residual leakage and variance by their full-state costs (eq:mr). -/
theorem post_le :
    post v M N n (lossOp (S₁)) + Fee.d*post v M N n V₁ ≤
      midM v (S₁) + Fee.d*midV v (S₁) := by
  unfold post midM midV
  rw [← spent_trace,← spent_trace]
  exact bound_right (residual_le v n) (D_pos _ _ (spent_pos _))

/-- Average propagated residual variance over the two orientations (eq:mr). -/
def postC := (post v M N n V₁ + post (reverse v) N M m V₂)/2

/-- Average propagated residual leakage over the two orientations (eq:mr). -/
def postM := (post v M N n (lossOp (S₁)) + post (reverse v) N M m (lossOp (S₂)))/2

/-- Decrease the marginals in the combined leakage and variance price (eq:mr). -/
theorem decrease :
    postM v M N m n + Fee.d*postC v M N m n + credit*vW v M N m n ≤
      mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N := by
  unfold postM postC mBar cBar
  linarith only [post_le v M N n,post_le (reverse v) N M m,
    mul_le_mul_of_nonneg_left (vW_le v M N m n) prices.2.2.le]

#print axioms vW_le
#print axioms input_average
#print axioms decrease
end Grove
end MIPStar.GapFormal.ScalePrice
