import Connes.GapFormal.RawPair

/-! costgrove.tex. Compare the between-line variation to deviation from point data. -/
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
omit [DecidableEq ι]
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Slots
variable (s : Slots e L T)

/-- Compare between-line and within-line variation for sampled point data (sec:grove). -/
lemma centered (f : Point F → ι → ℂ) :
    √(var (Lns) (s.along f)) ≤
      ratio * √((Lns).E (fun w => var (Par) (fun i => f (s.atPt w i)))) := by
  have a := (s.along_bound f).trans (mul_le_mul_of_nonneg_right
    (by norm_num [rep,W.s₀] : rep ≤ W.s₀) (var_nn _ _))
  have c : var (Pts) f = var (Lns) (s.along f) +
      (Lns).E (fun w => var (Par) (fun i => f (s.atPt w i))) := by
    simp only [var,s.along_mean,Draw.sub,s.mass (fun x => N₂ (f x))]
    unfold along
    abel
  rw [c] at a
  unfold ratio
  rw [← sqrt_mul (by norm_num [W.s₀] : 0 ≤ W.s₀/(1-W.s₀)),div_mul_eq_mul_div]
  apply sqrt_le_sqrt
  rw [le_div_iff₀ (by norm_num [W.s₀])]
  linarith only [a]
variable (f : Point F → ι → ℂ) (Y : L → T → ι → ℂ)

/-- Mean squared distance from a point function to the sampled line array (sec:grove). -/
def distance := (Lns).E (fun w => (Par).E (fun t => N₂ (f (s.atPt w t)-Y w t)))
/-- Mean parameter variance within a line (sec:grove). -/
def linePart := (Lns).E (fun w => var (Par) (Y w))
/-- Between-line variance of the parameter means (sec:grove). -/
def meanPart := var (Lns) (fun w => (Par).mean (Y w))

/-- The array distance is nonnegative (sec:grove). -/
lemma dist_nn : 0 ≤ distance s f Y := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _
/-- The within-line term is nonnegative (sec:grove). -/
lemma within_nn : 0 ≤ linePart Y := Draw.nn _ fun _ => var_nn _ _
/-- The between-line term is nonnegative (sec:grove). -/
lemma between_nn : 0 ≤ meanPart Y := var_nn _ _
/-- Control the variation of point averages using a nearby line array (sec:grove). -/
lemma point_motion :
    √(var (Lns) (s.along f)) ≤ ratio*(√(distance s f Y)+√(linePart Y)) := by
  refine (s.centered f).trans (mul_le_mul_of_nonneg_left ?_ ratio_nn)
  exact (Lns).lift_add (fun w => move_var (Par) (fun t => f (s.atPt w t)) (Y w))
    (fun _ => Draw.nn _ fun _ => sq_nonnegative _) (fun _ => var_nn _ _)

/-- Bound the variation of the line means by their motion and internal variance (sec:grove). -/
theorem line_motion :
    √(meanPart Y) ≤ (1+ratio)*√(distance s f Y)+ratio*√(linePart Y) := by
  have g := move_var (Lns) (fun w => (Par).mean (Y w)) (s.along f)
  refine (g.trans (add_le_add (sqrt_le_sqrt (y:=distance s f Y) ?_)
    (point_motion s f Y))).trans_eq (by ring)
  refine (Lns).mono fun w => ?_
  rw [Stack.flip_sub,along,← mean_diff]
  exact Draw.jensen _ _

#print axioms point_motion
#print axioms line_motion

end Slots
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
