import Connes.MatrixSupport.Trace
import Connes.ATCutCost.Assemble
import Connes.HeatPair

/-! Retain the displacement pairing from Heat in the Pulse channel. -/
namespace MIPStar.Connes.ATCutCost
open MIPStar.Connes.MatrixSupport

open AltPort
open Refine (Channel)
open scoped AltPort.CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] {U : Fin h → UnitaryMatrix d} {β x : ℝ}

theorem channel (a : Heat.Paired U x) (hb : x ≤ β) :
    ∃ c : Channel U β, Pulse.Profile c ∧ Contractive c ∧ BroadClip.PairBound c (2^26) := by
  obtain ⟨F,h1,ht,g,hp⟩ := a
  obtain ⟨T,hT,hone,htr,hpos⟩ := TraceDual.exists_trace_dual F h1 ht
  have hc := Refine.loosen g hb
  have hw : FiniteUCPDefectControl U F.toLinearMap Cover.kappa β := by
    refine ⟨hc.beta_nonneg,?_,hc.energy⟩
    intro X hx
    have t := hc.distance X hx
    rw [Thermal.coefficient] at t
    rw [Refine.gap_inverse]
    exact t.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) le_rfl)
  refine ⟨⟨F.toLinearMap,T,hT,h1,hone,ht,htr,fun _ hx => map_nonneg F hx,hpos,hw⟩,⟨hc,?_⟩,matrixUCP_matrixOpNorm_le F h1,hp⟩
  intro Y
  exact (hp Y).trans (mul_le_mul_of_nonneg_right (by norm_num) (matrixCoordinateEnergy_nonneg U Y))

open HalfStack (Stacked)
open SchurCut (Schedule)
variable [NeZero h] {γ ν ρ α Y b g η : ℝ}

theorem conditioned (U : Fin h → UnitaryMatrix d) (w : Heat.Paired U x)
    (hb : x ≤ β)
    (q : ∀ {c : Channel U β}, Pulse.Profile c → ProbeWindow.Approved (Layered.dilute U) η ρ)
    (sch : Schedule γ β ν η ρ) (z : Targets γ β ν ρ α Y b g (2^26)) :
    ∃ n m, Nonempty (Stacked U α Y (g/256) (FullCap.price d m b) n m) := by
  obtain ⟨c,f,hc,j⟩ := channel w hb
  exact build f hc j (by norm_num) (q f) sch z

end MIPStar.Connes.ATCutCost
