import Connes.GapFormal.GateCosts

/-! Dinur/paper/costdecode.tex. The mass and two variances of
an array of matches for a fixed label under uniform line sampling. -/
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

/-- A parameter test for every line with the uniform parameter law (sec:label). -/
structure Cloud (F B ι : Type) [Fintype F] [Field F] [Fintype B] [Fintype ι] [DecidableEq ι] where
  gate : Line F → Gate F B ι
  uniform : ∀ w, (gate w).p = (Draw.uniform F)

namespace Cloud
variable [DecidableEq ι] (d : Cloud F B ι) (u v : ι → ℂ)

/-- Array of tested vectors indexed by line and parameter (sec:label). -/
def response (w : Line F) := (d.gate w).sampled u
/-- Mean mismatch cost over uniform lines (sec:label). -/
def cost := (Lns).E fun w => (d.gate w).bad u
/-- Mean tested vector on a specified line (sec:label). -/
def meanHit (w : Line F) := (d.gate w).M *ᵥ u
/-- Grand mean of the tested vectors (sec:label). -/
def overall := (Lns).mean (d.meanHit u)
/-- Variance of the tested line means (sec:label). -/
def variation := var (Lns) (d.meanHit u)

/-- The mean mismatch cost is nonnegative (sec:label). -/
lemma nonneg : 0 ≤ d.cost u := (Lns).nn fun w => (d.gate w).bad_nn u

/-- Changing the input controls the change in root mean mismatch (sec:label). -/
lemma triangle : √(d.cost u) ≤ √(d.cost v)+√(N₂ (u-v)) := by
  have h := (Lns).lift_add (fun w => (d.gate w).bad_move u v)
    (fun w => (d.gate w).bad_nn v) (fun _ => sq_nonnegative _)
  rwa [Draw.const] at h

/-- A parameter average gives the line mean (sec:label). -/
lemma avg (w : Line F) : (Par).mean (d.response u w) = d.meanHit u w :=
  (d.uniform w) ▸ (d.gate w).expected u

/-- The cutoff controls mean within-line variance (sec:label). -/
lemma inside : within (d.response u) ≤ h*d.cost u := by
  rw [cost,← Draw.scale,within]
  refine Draw.mono _ fun w => ?_
  rw [← d.uniform w]
  exact (d.gate w).sampled_var _

/-- Between-line variance is the variation of the mean hits (sec:label). -/
lemma outside : between (d.response u) = d.variation u := by
  simp only [between,avg,variation]

/-- Control the point function through its distance to the tested array (sec:label). -/
lemma point_cost (f : Point F → ι → ℂ) [CharP F 2] (q : Fintype.card F = 2^18) :
    √(var (Lns) (meanLine c f)) ≤ ratio*√(dist c f (d.response u)) +
      ratio*√h*√(d.cost u) := by
  refine (point_motion c f (d.response u) q).trans ?_
  rw [mul_add,mul_assoc ratio]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [← sqrt_mul h_pos.le]; exact sqrt_le_sqrt (d.inside u)) ratio_nn)

/-- Use the point comparison to control variation of tested line means (sec:label). -/
lemma line_cost (f : Point F → ι → ℂ) [CharP F 2] (q : Fintype.card F = 2^18) :
    √(d.variation u) ≤ (1+ratio)*√(dist c f (d.response u)) +
      ratio*√h*√(d.cost u) := by
  rw [← d.outside,mul_assoc ratio]
  exact (line_motion c f _ q).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [← sqrt_mul h_pos.le]; exact sqrt_le_sqrt (d.inside u)) ratio_nn))

end Cloud
#print axioms Cloud.point_cost
#print axioms Cloud.line_cost
end Grove
end MIPStar.GapFormal.ScalePrice
