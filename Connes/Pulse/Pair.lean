module

public import Connes.Pulse.Profile
public import Connes.ThermalPair
public import Connes.Refine.Reconstruct

@[expose] public section
namespace MIPStar.Connes.Pulse

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] {U : Fin h → UnitaryMatrix d} {β x : ℝ}

theorem channel (a : Thermal.Paired U x) (hb : x ≤ β) :
    ∃ c : Channel U β, Profile c := by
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
  exact ⟨⟨F.toLinearMap,T,hT,h1,hone,ht,htr,fun _ hx => map_nonneg F hx,hpos,hw⟩,hc,hp⟩

end MIPStar.Connes.Pulse
