import Connes.GapFormal.CenteredLine

/-! Dinur/paper/costgrove.tex eq:largeractive and costdecode.tex
eq:cutoff. Move a point function to a nearby incidence function. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- Moving a vector array changes its standard deviation by at most the root mean square distance
(eq:largeractive). -/
lemma move_var (p : Draw A) (u v : A → ι → ℂ) :
    √(var p u) ≤ √(p.E fun z => N₂ (u z-v z)) + √(var p v) := by
  have h := p.lift_add (fun z => Stack.triangle (u z) (v z) (p.mean v))
    (fun z => sq_nonnegative _) (fun z => sq_nonnegative _)
  have a := sqrt_le_sqrt (var_at p u (p.mean v))
  have e : p.spread v (p.mean v) = var p v := by
    rw [p.spread_eq,ip_self,var]; ring
  rw [← e]
  exact a.trans h

variable (f : Point F → ι → ℂ) (Y : Line F → F → ι → ℂ)

/-- Mean squared distance of a point array from a line and parameter array (eq:largeractive). -/
def dist := (Lns).E (fun w => (Par).E (fun t => N₂ (f (point c w t)-Y w t)))
/-- Average variance over parameters within each line (eq:largeractive). -/
def within := (Lns).E (fun w => var (Par) (Y w))
/-- Variance across the parameter means of the lines (eq:largeractive). -/
def between := var (Lns) (fun w => (Par).mean (Y w))

/-- The mean squared distance is nonnegative (eq:largeractive). -/
lemma dist_nn : 0 ≤ dist c f Y := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _
/-- The mean within-line variance is nonnegative (eq:largeractive). -/
lemma within_nn : 0 ≤ within Y := Draw.nn _ fun _ => var_nn _ _
/-- The between-line variance is nonnegative (eq:largeractive). -/
lemma between_nn : 0 ≤ between Y := var_nn _ _

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Control the line averages of a point function using a nearby array (eq:largeractive). -/
lemma point_motion :
    √(var (Lns) (meanLine c f)) ≤ ratio*(√(dist c f Y)+√(within Y)) := by
  refine (centered_along c q f).trans (mul_le_mul_of_nonneg_left ?_ ratio_nn)
  exact (Lns).lift_add (fun w => move_var (Par) (fun t => f (point c w t)) (Y w))
    (fun _ => Draw.nn _ fun _ => sq_nonnegative _) (fun _ => var_nn _ _)

/-- Bound the variation of the nearby line means using incidence (eq:largeractive). -/
theorem line_motion :
    √(between Y) ≤ (1+ratio)*√(dist c f Y)+ratio*√(within Y) := by
  have g := move_var (Lns) (fun w => (Par).mean (Y w)) (meanLine c f)
  refine (g.trans (add_le_add (sqrt_le_sqrt (y:=dist c f Y) ?_)
    (point_motion c f Y q))).trans_eq (by ring)
  refine (Lns).mono fun w => ?_
  rw [Stack.flip_sub,meanLine,← mean_diff]
  exact Draw.jensen _ _

#print axioms point_motion
#print axioms line_motion
end Grove
end MIPStar.GapFormal.ScalePrice
