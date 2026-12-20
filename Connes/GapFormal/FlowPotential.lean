import Connes.GapFormal.FlowPenalty

/-! A compact maximum formulation of costflow.tex and costreuse.tex.
The final term pays the costrest.tex deficit directly at each pinching. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (P T Y : Op ι)


/-- Difference from the scalar upper price (sec:flow). -/
def slack (T : Op ι) := β • (1 : Op ι)-T

/-- Trace of the squared difference weighted by the price operator (sec:flow). -/
def cost := tr (P*(slack T * slack T))

/-- Bilinear energy term in the variation of the potential (sec:flow). -/
def energyPair := tr (T*(Y-D S Y))

/-- The return functional, scaled by θ (sec:flow). -/
def potential := θ*spectral clipped T - cost P T/2 -
  θ*ce*energy S T - mult/2*correction S T

/-- Add a linear trace perturbation to the potential (sec:flow). -/
def objective (η : ℝ) (X : Op ι) := potential S P X + η*tr X

/-- The averaged correction is continuous on the feasible set (sec:flow). -/
lemma cont_correction : ContinuousOn (correction S) (domain ι) := by
  unfold correction readings Draw.E
  apply continuousOn_finset_sum
  intro x _
  apply ContinuousOn.mul continuousOn_const
  apply continuousOn_finset_sum
  intro l _
  apply ContinuousOn.mul continuousOn_const
  apply spectral_cont deficit_cont (Continuous.continuousOn ?_)
    (fun X h => pinch_pos (S.P x l) h.1)
  unfold pinch
  fun_prop

/-- Pinching energy varies continuously with the operator (sec:flow). -/
lemma cont_energy : Continuous (energy S) := by
  have d : Continuous (D S) := by
    unfold D mix pinch
    fun_prop
  unfold energy
  exact (cont_trace.comp (continuous_id.mul continuous_id)).sub
    (cont_trace.comp (continuous_id.mul d))

/-- The quadratic price is continuous (sec:flow). -/
lemma cont_cost : Continuous (cost P) := by
  unfold cost slack
  apply cont_trace.comp
  fun_prop

/-- The perturbed potential is continuous on the feasible set (sec:flow). -/
lemma cont_objective (η : ℝ) : ContinuousOn (objective S P η) (domain ι) := by
  have c : ContinuousOn (spectral clipped (ι := ι)) (domain ι) :=
    spectral_cont (G := id) clipped_cont continuousOn_id (fun X e => e.1)
  exact ((((continuousOn_const.mul c).sub ((cont_cost P).continuousOn.div_const _)).sub
    (continuousOn_const.mul (cont_energy S).continuousOn)).sub
    (continuousOn_const.mul (cont_correction S))).add
    (continuousOn_const.mul cont_trace.continuousOn)

/-- The perturbed potential attains a maximum (sec:flow). -/
theorem exists_max (η : ℝ) :
    ∃ T ∈ domain ι, IsMaxOn (objective S P η) (domain ι) T :=
  domain_compact.exists_isMaxOn ⟨0,domain_zero⟩ (cont_objective S P η)

#print axioms exists_max
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
