import Connes.GapFormal.WordDistance
import Connes.GapFormal.MeanSurvival

/-! Dinur/paper/costramp.tex, final paragraph. The squared distance
is positive and bilinear in the two effects after word reversal. -/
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

open Real
variable (j : ℕ)
local notation "Dⱼ" => (distance v S R j)

variable (X D : Op ι) (Y E : Op κ)

/-- Weighted word distance preserves differences of left weights (sec:ramp). -/
lemma distance_sub_l :
    Dⱼ (X-D) Y = Dⱼ X Y - Dⱼ D Y := by
  simp only [distance,rep_sub,pair_sub_l,crossTerm,map_sub,Matrix.mul_sub,
    sub_mulVec,ip_sub_r]
  ring

/-- Weighted word distance preserves differences of right weights (sec:ramp). -/
lemma distance_sub_r :
    Dⱼ X (Y-E) = Dⱼ X Y - Dⱼ X E := by
  simp only [distance,rep_sub,pair_sub_r,crossTerm,map_sub,Matrix.sub_mul,
    sub_mulVec,ip_sub_r]
  ring

/-- Word distance is monotone in a positive left weight (sec:ramp). -/
lemma distance_left {X D : Op ι} {Y : Op κ} (h : X ≤ D) (p : 0 ≤ Y) :
    Dⱼ X Y ≤ Dⱼ D Y := by
  rw [← sub_nonneg,← distance_sub_l]
  exact distance_nn v S R j (sub_nonneg.mpr h) p

/-- Word distance is monotone in a positive right weight (sec:ramp). -/
lemma distance_right {X : Op ι} {Y E : Op κ} (p : 0 ≤ X) (h : Y ≤ E) :
    Dⱼ X Y ≤ Dⱼ X E := by
  rw [← sub_nonneg,← distance_sub_r]
  exact distance_nn v S R j p (sub_nonneg.mpr h)

/-- The two success and residual distances share one unweighted distance budget (sec:ramp). -/
theorem paired_distance :
    Dⱼ m.good n.W + Dⱼ m.W n.good ≤ Dⱼ 1 1 := by
  have b := (distance_right (S:=S) (R:=R) v j m.good_pos n.W_le)
  have c := (distance_left (S:=S) (R:=R) v j m.W_failure n.good_pos).trans
    (distance_right (S:=S) (R:=R) v j m.failure_pos n.good_le)
  rw [Player.failure,distance_sub_l] at c
  linarith only [b,c]

#print axioms paired_distance
end Grove
end MIPStar.GapFormal.ScalePrice
