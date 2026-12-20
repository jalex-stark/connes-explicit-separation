import Connes.GapFormal.GroveDrift
import Connes.GapFormal.ScanVariance

/-! Dinur/paper/costgrove.tex eq:largeractive. Use the opposite
factor C on each stacked vector and keep the corresponding local effect. -/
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

/-- Distance from the weighted remote point array to the sampled response (eq:largeractive). -/
def remoteChange (T : A → Op ι) (a : A) :=
  dist c (remoteArray v N e f (T a) a) ((d.screen ι N a).response (weight v (T a)))

omit [Fintype A] in
/-- Each remote squared distance is nonnegative (eq:largeractive). -/
lemma remote_nn (T : A → Op ι) (a : A) : 0 ≤ remoteChange v d N T a :=
  dist_nn _ _ _

omit [Fintype A] in
/-- Control a single weighted distance using the opposite variance (eq:largeractive). -/
lemma remote_cap (T : A → Op ι) (a : A) :
    remoteChange v d N T a ≤ pair v (Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
  let H := (BR).reader (S₂)
  let u := weight v (T a)
  have p := single_change H u (f a)
  have g : H.lines = through c := d.lines
  rw [g,through_E c (fun x w => changeAt H u x w (f a x))] at p
  have y : ip u (Channel.variance (primary H) *ᵥ u) =
      pair v (Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
    rw [← weighted_pair]
    unfold H
    rw [Actor.var_op]
    rfl
  refine (le_of_eq ?_).trans (p.trans_eq y)
  refine Draw.cong _ fun w => Draw.cong _ fun t => ?_
  unfold H changeAt
  rw [Actor.mean_op,Cloud.response,Gate.sampled,Design.single]
  rfl

/-- Sum weighted distances while retaining the Gram weight on the local side (eq:largeractive). -/
theorem remote_total (T : A → Op ι) :
    ∑ a, remoteChange v d N T a ≤
    pair v (∑ a, Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
  rw [pair_sum_l]
  exact sum_le_sum fun a _ => remote_cap v d N T a

/-- Variation of the remote line means for one weighted label (eq:largeractive). -/
def moving (T : A → Op ι) (a : A) :=
  (d.screen ι N a).variation (weight v (T a))

/-- Bound stacked variation using remote changes and mismatch (eq:largeractive). -/
theorem moving_cost [CharP F 2] (q : Fintype.card F = 2^18) (T : A → Op ι) :
    √(∑ a, moving v d N T a) ≤
      (1+ratio)*√(pair v (∑ a, Bridge.gram (T a)) (Channel.variance (primary (S₂)))) +
      ratio*√h*√(∑ a, miss v d N T a) := by
  have r := ratio_nn
  have a := Costs.bound (remote_nn v d N T) (remote_total v d N T)
  have b := Costs.root (miss_nn v d N T)
  refine ((a.scale (by positivity : 0 ≤ 1+ratio)).plus
    (b.scale (by positivity : 0 ≤ ratio*√h))).cover (fun a => var_nn _ _) ?_
  exact fun a => Cloud.line_cost c _ _ _ q

#print axioms remote_total
#print axioms moving_cost
end Grove
end MIPStar.GapFormal.ScalePrice
