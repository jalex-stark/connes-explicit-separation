import Connes.GapFormal.RawGate
import Connes.GapFormal.RawAlong

/-! costgrove.tex. Mismatch and variance of all parameterized line gates. -/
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

/-- Raw parameter tests with the same uniform parameter law on every line (sec:grove). -/
structure Cloud (L T B ι : Type) [Fintype L] [Fintype T] [Nonempty T]
    [Fintype B] [Fintype ι] [DecidableEq ι] where
  gate : L → Gate T B ι
  uniform : ∀ w, (gate w).p = (Draw.uniform T)

namespace Cloud
variable (d : Cloud L T B ι) (u v : ι → ℂ)

/-- Sampled response at each line and parameter (sec:grove). -/
def response (w : L) := (d.gate w).sampled u
/-- Average raw mismatch over the lines (sec:grove). -/
def cost := (Lns).E fun w => (d.gate w).bad u
/-- Mean matched vector on one raw line (sec:grove). -/
def meanHit (w : L) := (d.gate w).M *ᵥ u
/-- Average of the matched line means (sec:grove). -/
def overall := (Lns).mean (d.meanHit u)
/-- Between-line variance of the matched means (sec:grove). -/
def variation := var (Lns) (d.meanHit u)

/-- Average raw mismatch is nonnegative (sec:grove). -/
lemma nonneg : 0 ≤ d.cost u := (Lns).nn fun w => (d.gate w).bad_nn u

/-- Root average mismatch changes by at most the vector distance (sec:grove). -/
lemma triangle : √(d.cost u) ≤ √(d.cost v)+√(N₂ (u-v)) := by
  have err := (Lns).lift_add (fun w => (d.gate w).bad_move u v)
    (fun w => (d.gate w).bad_nn v) (fun _ => sq_nonnegative _)
  rwa [Draw.const] at err

omit [Nonempty L] in
/-- The parameter mean gives the matched line mean (sec:grove). -/
lemma avg (w : L) : (Par).mean (d.response u w) = d.meanHit u w :=
  (d.uniform w) ▸ (d.gate w).expected u

/-- Pay for internal variance using the raw match cutoff (sec:grove). -/
lemma inside : Slots.linePart (d.response u) ≤ err*d.cost u := by
  rw [cost,← Draw.scale,Slots.linePart]
  refine Draw.mono _ fun w => ?_
  rw [← d.uniform w]
  exact (d.gate w).sampled_var _

/-- Identify the between-line cost with variation of the matched means (sec:grove). -/
lemma outside : Slots.meanPart (d.response u) = d.variation u := by
  simp only [Slots.meanPart,avg,variation]
/-- Control line variation using nearby point data and raw mismatch (sec:grove). -/
lemma line_cost (s : Slots e L T) (f : Point F → ι → ℂ) :
    √(d.variation u) ≤ (1+ratio)*√(Slots.distance s f (d.response u)) +
      ratio*√err*√(d.cost u) := by
  rw [← d.outside,mul_assoc ratio]
  exact (s.line_motion f _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [← sqrt_mul err_pos.le]; exact sqrt_le_sqrt (d.inside u)) ratio_nn))
/-- Residual from the matched mean at a given line (sec:grove). -/
def residual (w : L) := v - d.meanHit u w
/-- Squared displacement from the overall matched mean (sec:grove). -/
def drift := N₂ (v-d.overall u)

/-- Use separate weights on the mean and centered residual pairings (sec:grove). -/
lemma weighted_inner :
    2*(Lns).E (fun w => ip (d.residual v v w) (d.residual u v w)) ≤
    d.cost v + d.drift u v + d.variation v + d.variation u/2 := by
  have g := Grove.Cloud.split_inner (Lns) (d.residual v v) (d.residual u v)
  unfold residual at g
  simp only [Grove.Cloud.var_sub,mean_diff,mean_const] at g
  refine g.trans (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl)
  refine Draw.mono _ fun w => ?_
  have t := Leakage.effect v (d.gate w).J_pos (d.gate w).J_le
  rw [Gate.J,sub_mulVec,one_mulVec] at t
  rw [Gate.bad,Gate.J,sub_mulVec,one_mulVec]
  exact t

/-- Bound active raw mismatch by displacement, both variations and a mixed term (sec:grove). -/
theorem active :
    d.cost v ≤ d.drift u v + d.variation v + d.variation u/2 +
      2*err*√(d.cost v)*√(d.cost u) := by
  have e := (Lns).mono fun w => (d.gate w).active u v
  have a := (Lns).cs (fun w => (d.gate w).bad_nn v) (fun w => (d.gate w).bad_nn u)
    (fun _ => le_rfl)
  have k := mul_le_mul_of_nonneg_left a err_pos.le
  have b := d.weighted_inner u v
  simp only [mul_assoc,Draw.add,Draw.scale,Gate.J,sub_mulVec,one_mulVec] at e
  unfold residual meanHit at b
  unfold cost at b ⊢
  linarith only [e,k,b]

end Cloud
#print axioms Cloud.active
#print axioms Cloud.line_cost
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
