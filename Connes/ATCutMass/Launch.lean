module

public import Connes.ATCutMass.Seed
public import Connes.ATCutMass.Start

@[expose] public section
/-! Adapt SchurCut.Launch. The first spectral cut uses only a mass bound for coarea. The
weighted test, independently, controls the half-coverage deficit. -/
namespace MIPStar.Connes.ATCutMass
open HighStart (Stage Launch)
open ThomGame.Analysis Ramp
open Refine (Channel)
open Aperture (Seed)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
variable {β ν ρ m e γ q : ℝ} {c : Channel U β}

theorem launch (s : Seed c n γ 3) (t : Reserve s ν ρ) (hg : 0 < γ)
    (r : Launch γ β ν ρ m e q) :
    Nonempty (Stage s 0 m e (19/16*γ+8/5*q)) := by
  let Z := fun i => c.symm (s.Q i)
  have hm := r.pos
  have ha : 0 < 1-2*m := by linarith only [r.edge]
  obtain ⟨z,hz,hE⟩ := exists_matrixFamilySpectralCut_energy_le Z
    (fun i => Matrix.nonneg_iff_posSemidef.mp (c.symm_pos (s.proj i).nonneg))
    U (1-2*m) (1-m) ha (by linarith only [hm])
  have hmass : ∑ i, (normalizedTrace (Z i)).re ≤ 11/4 := by
    simpa only [Z,c.symm_trace] using s.mass
  have he : (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (Z i) z)) ≤ e := by
    refine hE.trans ?_
    rw [show 1-m-(1-2*m) = m by ring]
    apply (div_le_iff₀ hm).mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg r.budget hm.le,?_⟩
    exact (mul_le_mul (div_le_div_of_nonneg_right hmass (by positivity))
      (c.energy_bound _ (fun i => (s.proj i).nonneg) (by positivity) s.bound)
      (Finset.sum_nonneg (fun i _ => matrixCoordinateEnergy_nonneg _ _)) (by positivity)).trans r.coarea
  let b : Round (symmetric c) s.Q m e := ⟨s.proj,ha,z,hz,he⟩
  exact ⟨b.Q,b.proj,b.energy,t r.pos hz.2 r.coverage,r.pos.le,r.growth,b.high⟩

end MIPStar.Connes.ATCutMass
