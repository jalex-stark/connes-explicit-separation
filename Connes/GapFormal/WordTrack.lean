import Connes.GapFormal.DiscountHead

/-! Dinur/paper/costbatch.tex. The two traces on the residual input
and the same traces after averaging the remaining length geometrically. -/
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

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

open Fee
variable (j : ℕ)
local notation "C₁" => (Channel.variance (primary S))
local notation "C₂" => (Channel.variance (primary R))

variable (X : Op ι) (Y : Op κ)

/-- Average of two iterated observables paired with opposite residuals (sec:ramp). -/
def track :=
  (pair v (repeatL S j X) n.W + pair v m.W (repeatL R j Y))/2

/-- Continue a fixed length by an independent geometric tail (sec:ramp). -/
def future := track v m n j (geo S X) (geo R Y)

/-- Directional variance contribution at a specified length (sec:ramp). -/
def lengthC := track v m n j C₁ C₂
/-- Directional variance after the geometric continuation (sec:ramp). -/
def futureC := future v m n j C₁ C₂
/-- Successful mass after the geometric continuation (sec:ramp). -/
def futureS := future v m n j m.good n.good
/-- Weighted cost of both future contributions (sec:ramp). -/
def futureCost := Bill.u*futureC v m n j + Bill.G₀*futureS v m n j

/-- Unroll the geometric average after a fixed word (sec:ramp). -/
lemma geo_word :
    repeatL S j (geo S X) =
    Bill.w • repeatL S j X + α • repeatL S (j+1) (geo S X) := by
  rw [prev]
  change repLin S j (geo S X) =
    Bill.w • repLin S j X + α • repLin S j (L S (geo S X))
  conv_lhs => rw [geo_eq,map_add,map_smul,map_smul]
  rfl

/-- Separate the first term of the future observable (sec:ramp). -/
theorem future_step :
    future v m n j X Y =
    Bill.w*track v m n j X Y + α*future v m n (j+1) X Y := by
  unfold future track
  rw [geo_word,geo_word (S:=R)]
  simp only [pair_add_left,pair_add_right,pair_smul_l,pair_smul_r]
  ring

/-- Bound a continued observable by the initial residual mass (sec:ramp). -/
theorem future_cap (h : X ≤ 1) (g : Y ≤ 1) :
    future v m n j X Y ≤ res₂ v m n := by
  rw [future,track,res₂,add_comm (pair v m.W 1)]
  exact div_le_div_of_nonneg_right (add_le_add
    (pair_le_l v ((rep_mono S j (geo_bound S h)).trans (rep_le ..)) n.W_pos)
    (pair_le_r v m.W_pos ((rep_mono R j (geo_bound R g)).trans (rep_le ..)))) (by norm_num)

#print axioms future_step
#print axioms future_cap
end Grove
end MIPStar.GapFormal.ScalePrice
