import Connes.GapFormal.RawDrift

/-! costgrove.tex. Transfer active mass through a single raw-line reading. -/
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

/-- Distance between the raw sampled response and the weighted remote point values (sec:grove). -/
def remoteChange (T : A → Op ι) (a : A) :=
  Slots.distance s (remoteArray v N e f (T a) a) ((d.screen ι a).response (weight v (T a)))

omit [Fintype A] in
/-- The raw weighted distance is nonnegative (sec:grove). -/
lemma remote_nn (T : A → Op ι) (a : A) : 0 ≤ remoteChange v N d T a :=
  Slots.dist_nn _ _ _

omit [Fintype A] in
/-- Bound one label's distance by the remote variance with its local weight (sec:grove). -/
lemma remote_cap (T : A → Op ι) (a : A) :
    remoteChange v N d T a ≤ pair v (Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
  let H := (BR).reader (S₂)
  let u := weight v (T a)
  have p := single_change H u (f a)
  have g : H.lines = e.lines := rfl
  rw [g,s.incidence (fun x w => changeAt H u x w (f a x))] at p
  have y : ip u (Channel.variance (primary H) *ᵥ u) =
      pair v (Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
    rw [← weighted_pair]
    unfold H
    rw [Actor.var_op]
    rfl
  refine (le_of_eq ?_).trans (p.trans_eq y)
  refine Draw.cong _ fun w => Draw.cong _ fun t => ?_
  unfold H changeAt
  rw [Actor.mean_op,Cloud.response,Gate.sampled,Review.single]
  rfl

/-- Keep the total local weight when adding the variance costs (sec:grove). -/
theorem remote_total (T : A → Op ι) :
    ∑ a, remoteChange v N d T a ≤
    pair v (∑ a, Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
  rw [pair_sum_l]
  exact sum_le_sum fun a _ => remote_cap v N d T a

/-- Variation of the raw line means under a chosen weight (sec:grove). -/
def moving (T : A → Op ι) (a : A) :=
  (d.screen ι a).variation (weight v (T a))

/-- Control the total raw variation by the changes and mismatch (sec:grove). -/
theorem moving_cost (T : A → Op ι) :
    √(∑ a, moving v N d T a) ≤
      (1+ratio)*√(pair v (∑ a, Bridge.gram (T a)) (Channel.variance (primary (S₂)))) +
      ratio*√err*√(∑ a, miss v N d T a) := by
  have r := ratio_nn
  have a := Costs.bound (remote_nn v N d T) (remote_total v N d T)
  have b := Costs.root (miss_nn v N d T)
  refine ((a.scale (by positivity : 0 ≤ 1+ratio)).plus
    (b.scale (by positivity : 0 ≤ ratio*√err))).cover (fun a => var_nn _ _) ?_
  exact fun a => Cloud.line_cost _ _ s _

#print axioms remote_total
#print axioms moving_cost

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
