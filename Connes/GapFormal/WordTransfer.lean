import Connes.GapFormal.WordSplit

/-! Dinur/paper/costenergy.tex eq:wordtransfer, costramp.tex.
The two root transfers share the discrepancy on the two orientations. -/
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

/-- The squared gap between the root costs is bounded by word distance (eq:wordtransfer). -/
lemma cross_gap {X : Op ι} {Y : Op κ} (h : 0 ≤ X) (k : 0 ≤ Y) :
    (√(pair v (repeatL S j X) Y)-√(pair v X (repeatL R j Y)))^2 ≤ Dⱼ X Y := by
  rw [sub_sq,sq_sqrt (pair_nn v (rep_pos _ _ _ h) k),
    sq_sqrt (pair_nn v h (rep_pos _ _ _ k)),distance]
  linarith only [cross_bound v S R j h k]

/-- Mean successful mass after j applications of the principal channel (eq:wordtransfer). -/
def survived :=
  (pair v (repeatL S j m.good) n.W + pair v m.W (repeatL R j n.good))/2

/-- Transfer residual survival across players with a common discrepancy cost (eq:wordtransfer). -/
theorem word_transfer (hj : 0 < j) :
    survived v m n j ≤
    (√(Dⱼ 1 1/2) + √((1+2*(j:ℝ))*err₂ v m n))^2 := by
  have a := cross_gap (S:=S) (R:=R) v j m.good_pos n.W_pos
  have b := cross_gap (S:=S) (R:=R) v j m.W_pos n.good_pos
  have c := survive_cost v m n j hj
  have d := survive_cost (reverse v) n m j hj
  rw [flip_pair] at d
  have k := root_two
    (distance_nn v S R j m.good_pos n.W_pos)
    (pair_nn v m.good_pos (rep_pos R j _ n.W_pos))
    (distance_nn v S R j m.W_pos n.good_pos)
    (pair_nn v (rep_pos S j _ m.W_pos) n.good_pos)
  have l : √(pair v (repeatL S j m.good) n.W) ≤
      √(Dⱼ m.good n.W)+√(pair v m.good (repeatL R j n.W)) :=
    sub_le_iff_le_add.mp (le_sqrt_of_sq_le a)
  have r : √(pair v m.W (repeatL R j n.good)) ≤
      √(Dⱼ m.W n.good)+√(pair v (repeatL S j m.W) n.good) := by
    rw [← sub_le_iff_le_add]
    apply le_sqrt_of_sq_le
    rwa [sub_sq_comm]
  refine (sqrt_le_iff.mp (le_trans ?_ (k.trans ?_))).2
  · exact sqrt_le_sqrt (div_le_div_of_nonneg_right
      (add_le_add (sqrt_le_iff.mp l).2 (sqrt_le_iff.mp r).2) (by norm_num))
  · refine add_le_add (sqrt_le_sqrt (div_le_div_of_nonneg_right
      (paired_distance v m n j) (by norm_num))) (sqrt_le_sqrt ?_)
    rw [err₂]
    linarith only [c,d]

#print axioms word_transfer
end Grove
end MIPStar.GapFormal.ScalePrice
