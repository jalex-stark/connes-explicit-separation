import Connes.GapFormal.GateCloud

/-! Dinur/paper/costdecode.tex eq:cutoff. Average one line bound
and use incidence only on the point function, for each fixed label. -/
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

namespace Cloud
variable [DecidableEq ι] (d : Cloud F B ι) (u v : ι → ℂ)

variable (D : Point F → ι → ℂ) (U V : Line F → F → ι → ℂ)

/-- Mean squared size of a line and parameter array (eq:cutoff). -/
def size₂ := (Lns).E fun w => (Par).E fun t => N₂ (U w t)
/-- Mean mismatch on the line averages of a point function (eq:cutoff). -/
def projected := (Lns).E fun w => (d.gate w).bad (meanLine c D w)

omit [DecidableEq ι] in
/-- Mean squared size is nonnegative (eq:cutoff). -/
lemma size_nn : 0 ≤ size₂ U := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _

/-- Pass from the overall mean to line means at the cost of their variation (eq:cutoff). -/
lemma cost_project :
    √(d.cost ((Pts).mean D)) ≤ √(d.projected c D) + √(var (Lns) (meanLine c D)) := by
  have k := (Lns).lift_add
    (fun w => (d.gate w).bad_move ((Pts).mean D) (meanLine c D w))
    (fun w => (d.gate w).bad_nn _) (fun _ => sq_nonnegative _)
  have e : (Lns).E (fun w => N₂ ((Pts).mean D - meanLine c D w)) =
      var (Lns) (meanLine c D) := by
    simp only [Stack.flip_sub ((Pts).mean D)]
    change (Lns).spread (meanLine c D) _ = _
    rw [Draw.spread_eq,mean_line,ip_self,var,mean_line]
    ring
  rwa [e] at k

variable (e : ∀ w t, D (point c w t) = U w t + V w t + d.response u w t)
  (k : ∀ w t, (d.gate w).test t *ᵥ V w t = V w t)
include e k

/-- Average the line cutoff estimate over all lines (eq:cutoff). -/
lemma projection :
    √(d.projected c D) ≤ √(size₂ U)+√h*√(size₂ V)+h*√(d.cost u) := by
  have a := Draw.Pays.root (Lns)
    (fun w => (Par).nn (fun t => sq_nonnegative (U w t)))
  have b := Draw.Pays.root (Lns)
    (fun w => (Par).nn (fun t => sq_nonnegative (V w t)))
  have f := Draw.Pays.root (Lns) (fun w => (d.gate w).bad_nn u)
  refine ((a.add (b.scale (sqrt_nonneg h))).add (f.scale h_pos.le)).covers
    (fun w => (d.gate w).bad_nn _) (fun w => ?_)
  have l := (d.gate w).cutoff u (U w) (V w) (k w)
  rw [d.uniform] at l
  simp only [meanLine,e,response]
  exact l

/-- Combine the cutoff estimate with centered point incidence (eq:cutoff). -/
theorem cutoff [CharP F 2] (q : Fintype.card F = 2^18) :
    √(d.cost ((Pts).mean D)) ≤ √(size₂ U)+√h*√(size₂ V)+ratio*√(dist c D (d.response u)) +
      (h + ratio*√h)*√(d.cost u) := by
  exact (d.cost_project c D).trans ((add_le_add
    (d.projection c u D U V e k) (d.point_cost c u D q)).trans_eq (by ring))

end Cloud
#print axioms Cloud.projection
#print axioms Cloud.cutoff
end Grove
end MIPStar.GapFormal.ScalePrice
