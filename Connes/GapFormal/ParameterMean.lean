import Connes.GapFormal.PredictionScore

/-! Dinur/paper/costdecode.tex eq:cutoff. Transpose the centered
incidence estimate to average point data over an announced line. -/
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

/-- Point at a given parameter on a line in the chosen chart (eq:cutoff). -/
def point (w : Line F) (t : F) := c.symm (run w t)
/-- Average a scalar point function along a line (eq:cutoff). -/
def along (f : Point F → ℝ) (w : Line F) := (Par).E fun t => f (point c w t)

/-- A uniform line and parameter give a uniform point (eq:cutoff). -/
lemma points (f : Point F → ℝ) :
    (Lns).E (fun w => (Par).E (fun t => f (point c w t))) = (Pts).E f := by
  simpa only [point,Draw.const] using (through_E c (fun x _ => f x)).symm

/-- Point and line averaging are adjoint for the uniform laws (eq:cutoff). -/
lemma adjoint (f : Point F → ℝ) (g : Line F → ℝ) :
    (Pts).E (fun x => f x*atPoint c g x) = (Lns).E fun w => along c f w*g w := by
  simpa only [point,atPoint,along,Draw.scale,Draw.scale'] using
    through_E c (fun x w => f x*g w)

/-- Pointwise averaging of incident lines preserves the overall mean (eq:cutoff). -/
lemma passed (g : Line F → ℝ) : (Pts).E (atPoint c g) = (Lns).E g := by
  conv_rhs => rw [← marginal c,Draw.bind_E]
  rfl

/-- Express line mean variance by a point and incidence covariance (eq:cutoff). -/
lemma covariance (f : Point F → ℝ) :
    (Pts).E (fun x => f x*atPoint c (along c f) x) -
    (Pts).E f*(Pts).E (atPoint c (along c f)) = Moving.variance (Lns) (along c f) := by
  rw [adjoint,passed,Moving.variance,show (Lns).E (along c f) = (Pts).E f from points c f]
  simp only [pow_two]

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Transfer the centered incidence bound to line averages (eq:cutoff). -/
theorem along_bound (f : Point F → ℝ) :
    Moving.variance (Lns) (along c f) ≤ W.s₀ * Moving.variance (Pts) f := by
  have s : 0 < W.s₀ := by norm_num [W.s₀]
  have e := Curve.young (Pts) f (atPoint c (along c f)) s
  rw [covariance] at e
  have k := mul_le_mul_of_nonneg_left (line_bound c q (along c f)) (inv_nonneg.mpr s.le)
  rw [← mul_assoc,inv_mul_cancel₀ s.ne',one_mul] at k
  linarith only [e,k,le_abs_self (Moving.variance (Lns) (along c f))]

#print axioms along_bound
end Grove
end MIPStar.GapFormal.ScalePrice
