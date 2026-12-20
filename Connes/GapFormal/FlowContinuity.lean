import Connes.GapFormal.FlowToll
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! costreuse.tex. Continuous spectral trace functionals on the positive cone.
Agreement with the finite spectral calculus used for the insertion identities. -/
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

open Penalty

/-- Positive shortfall below the retained threshold (sec:reuse). -/
def shortfall (s : ℝ) := max (keep-s) 0
/-- Square of the retained shortfall (sec:reuse). -/
def deficit (s : ℝ) := shortfall s ^ 2

/-- The clipped cubic is continuous (sec:reuse). -/
lemma clipped_cont : Continuous clipped := by
  unfold clipped cubic excess
  fun_prop

/-- The squared shortfall is continuous (sec:reuse). -/
lemma deficit_cont : Continuous deficit := by
  unfold deficit shortfall
  fun_prop

/-- Trace of a continuous functional calculus expression (sec:reuse). -/
def spectral (f : ℝ → ℝ) (X : Op ι) := tr (cfc f X)

/-- Identify the continuous and finite spectral trace evaluations (sec:reuse). -/
lemma spectral_eq {X : Op ι} (h : 0 ≤ X) (f : ℝ → ℝ) :
    spectral f X = tr (fc h f) := by
  rw [spectral,h.posSemidef.isHermitian.cfc_eq]
  rfl

/-- Continuity of spectral traces along a continuous Hermitian family (sec:reuse). -/
lemma spectral_cont {D : Set (Op ι)} {f : ℝ → ℝ} (h : Continuous f)
    {G : Op ι → Op ι} (g : ContinuousOn G D) (p : ∀ X ∈ D, 0 ≤ G X) :
    ContinuousOn (fun X => spectral f (G X)) D := by
  letI : CStarAlgebra (Op ι) := {}
  have k : ContinuousOn (fun X => cfc f (G X)) D :=
    g.cfc_of_mem_nhdsSet (s := Set.univ) f Filter.univ_mem
      (fun X e => (p X e).posSemidef.isHermitian) h.continuousOn
  exact cont_trace.comp_continuousOn k

#print axioms spectral_eq
#print axioms spectral_cont
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
