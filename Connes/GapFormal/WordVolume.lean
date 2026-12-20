import Connes.GapFormal.WordTransfer

/-! Dinur/paper/costbatch.tex, principal survival. Account for
all the lost mass in the initial state, averaged over orientations. -/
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

variable (j : ℕ)
local notation "Dⱼ" => (distance v (S₁) (S₂) j)
local notation "p₂" => (e.rawP M N v)

/-- Mean surviving mass after a fixed word length (sec:ramp). -/
def volume :=
  (pair v (repeatL (S₁) j 1) 1 + pair v 1 (repeatL (S₂) j 1))/2

/-- Mass lost by that length (sec:ramp). -/
def lost := N₂ v - volume v (e:=e) M N j

/-- Unused part of the linear upper bound on lost mass (sec:ramp). -/
def slack := (j:ℝ)*p₂ - lost v (e:=e) M N j

/-- Loss at length one is the average input variance (sec:ramp). -/
lemma loss_one : lost v (e:=e) M N 1 = vBar v e M N := by
  have l : inputV v (S₁) = pair v V₁ 1 := (left_form v V₁).symm
  have r : inputV (reverse v) (S₂) = pair v 1 V₂ := (right_form v V₂).symm
  simp only [lost,volume,repeatL,Function.iterate_one,L_one,pair_sub_l,pair_sub_r,
    pair_one,vBar,l,r]
  ring

/-- Bound the loss of a power of the joint agreement by length times point loss (sec:ramp). -/
lemma K_cost :
    N₂ v - ip v (K (S₁) (S₂)^j *ᵥ v) ≤ (j:ℝ)*p₂ := by
  have a := to_forms (power_loss (K_pos (S₁) (S₂)) j) v
  rw [sub_mulVec,one_mulVec,ip_sub_r,ip_self,smul_mulVec,ip_smul_r] at a
  rw [← primary_score]
  exact a

/-- Half the unweighted word distance fits in the unused mass budget (sec:ramp). -/
theorem distance_cap : Dⱼ 1 1/2 ≤ slack v (e:=e) M N j := by
  rw [slack,lost,volume,distance,crossTerm,map_one,map_one,Matrix.one_mul,Matrix.mul_one]
  linarith only [K_cost v (e:=e) M N j]

/-- The unused mass budget is nonnegative (sec:ramp). -/
lemma slack_nn : 0 ≤ slack v (e:=e) M N j :=
  le_trans (div_nonneg (distance_nn v (S₁) (S₂) j zero_le_one zero_le_one) (by norm_num))
    (distance_cap v M N j)

/-- Bound survival by the length-dependent slack and prediction cost (sec:ramp). -/
theorem transfer_price (hj : 0 < j) :
    survived v m n j ≤
    (√(slack v (e:=e) M N j) + √((1+2*(j:ℝ))*err₂ v m n))^2 := by
  exact (word_transfer v m n j hj).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add (sqrt_le_sqrt (distance_cap v M N j)) le_rfl) _)

#print axioms loss_one
#print axioms slack_nn
#print axioms transfer_price
end Grove
end MIPStar.GapFormal.ScalePrice
