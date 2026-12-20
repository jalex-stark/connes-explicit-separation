import Connes.GapFormal.Geometric

/-! Dinur/paper/costcharge.tex eq:charge. Move the whole geometric
inverse across a trace, including in the noncommuting case. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

open Fee

open HS
variable (X Y : Op ι)
omit [DecidableEq ι] in
/-- Real trace commutes with a finite matrix average (eq:charge). -/
lemma mixed_trace (p : Draw A) (T : A → Op ι) :
    tr (mix p.w T) = p.E (fun a => tr (T a)) := by
  simp only [mix,tr_sum,tr_smul,Draw.E]

omit [DecidableEq ι] in
/-- Move a sandwich across a trace pairing (eq:charge). -/
lemma turn (Z : Op ι) : tr (Z*X*Z*Y) = tr (X*(Z*Y*Z)) := by
  rw [← Matrix.mul_assoc X,← Matrix.mul_assoc X,rotate _ Z]
  simp only [Matrix.mul_assoc]

/-- The mean channel is symmetric for the trace pairing (eq:charge). -/
theorem L_trace : tr (L S X * Y) = tr (X * L S Y) := by
  simp only [L,← m_right,← m_left,mixed_trace,Matrix.sum_mul,Matrix.mul_sum,tr_sum,turn X Y]

/-- The pinching channel is symmetric for the trace pairing (eq:charge). -/
theorem D_trace : tr (D S X * Y) = tr (X * D S Y) := by
  simp only [D,← m_right,← m_left,mixed_trace,HS.pinch,Matrix.sum_mul,Matrix.mul_sum,
    tr_sum,turn X Y]

/-- The discounted difference is symmetric for the trace pairing (eq:charge). -/
theorem step_trace : tr (step S X * Y) = tr (X * step S Y) := by
  simp only [step_eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    tr_sub,tr_smul,L_trace]

/-- The inverse is symmetric for the trace pairing (eq:charge). -/
theorem resol_trace : tr (resol S X * Y) = tr (X * resol S Y) := by
  have e := step_trace S (resol S X) (resol S Y)
  rw [step_resol,step_resol] at e
  exact e.symm

/-- The geometric average is symmetric for the trace pairing (eq:charge). -/
theorem geo_trace : tr (geo S X * Y) = tr (X * geo S Y) := by
  rw [geo,LinearMap.smul_apply,LinearMap.smul_apply,Matrix.smul_mul,Matrix.mul_smul,
    tr_smul,tr_smul,resol_trace]

#print axioms L_trace
#print axioms D_trace
#print axioms resol_trace
#print axioms geo_trace
end Channel
end MIPStar.GapFormal.ScalePrice
