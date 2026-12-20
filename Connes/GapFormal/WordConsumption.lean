import Connes.GapFormal.WordTrack

/-! Dinur/paper/costbatch.tex. The increase of full trace loss
covers the next directional term for both residual densities. -/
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

local notation "δ" => (slack v (e:=e) M N)
open Fee

omit [DecidableEq F] in
/-- Primary variance is at most the identity (sec:ramp). -/
lemma variance_one (S : Scan F ι) : Channel.variance (primary S) ≤ 1 := by
  have a := L_pos S 1 zero_le_one
  rwa [L_one,sub_nonneg] at a

/-- Charge the next directional variance to the increase in lost mass (sec:ramp). -/
theorem consume : lengthC v m n j ≤ p₂+δ j-δ (j+1) := by
  have a := pair_le_r v (rep_pos (S₁) j _ (Player.primary_pos (S₁))) n.W_le
  have b := pair_le_l v m.W_le (rep_pos (S₂) j _ (Player.primary_pos (S₂)))
  simp only [lengthC,track,slack,lost,volume,Nat.cast_add,Nat.cast_one,prev,L_one,
    rep_sub,pair_sub_l,pair_sub_r]
  linarith only [a,b]

/-- Bound the future cost uniformly in the starting length (sec:ramp). -/
lemma future_limit :
    futureCost v m n j ≤ (Bill.u+Bill.G₀)*res₂ v m n := by
  rw [futureCost,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (future_cap v m n j _ _ (variance_one _) (variance_one _))
      Bill.u_pos.le)
    (mul_le_mul_of_nonneg_left (future_cap v m n j _ _ m.good_le n.good_le) Bill.g_pos.le)

/-- Split the future cost into current and discounted future terms (sec:ramp). -/
lemma expand_future :
    futureCost v m n j = Bill.w*(Bill.u*lengthC v m n j + Bill.G₀*survived v m n j) +
      α*futureCost v m n (j+1) := by
  unfold futureCost futureC futureS
  rw [future_step v m n j V₁ V₂,future_step v m n j m.good n.good]
  unfold lengthC track survived
  ring

/-- The mean prediction error is nonnegative (sec:ramp). -/
lemma err_nn : 0 ≤ err₂ v m n :=
  div_nonneg (add_nonneg (bad_pos ..) (bad_pos ..)) (by norm_num)

#print axioms consume
#print axioms expand_future
end Grove
end MIPStar.GapFormal.ScalePrice
