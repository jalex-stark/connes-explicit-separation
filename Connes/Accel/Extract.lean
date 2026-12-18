module

public import Connes.Accel.Seed
public import Connes.Accel.Recurrence
public import Connes.Accel.Project

@[expose] public section
/-! Weighted extraction for a target exponent between 64 and 2000.
The strong relations use the requested tolerance. The centralizer z and
the final signed relation use a separate coarse tolerance. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted Matrix
variable {d k : ℕ} [NeZero d]

theorem extract_pair (m g : ℕ) (hm : 64 ≤ m) (hm' : m ≤ 2000) (hg : g ≤ m/2)
    (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 ≤ θ) (hle : θ ≤ (1/2:ℝ)^(m+159)) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Six n, U.Inputs ((1/2:ℝ)^m) ((1/2:ℝ)^g) := by
  obtain ⟨P,h0,hp,hz⟩ := seed_of_weight (m:=m) T u v hθ hle hT h hw
  obtain ⟨_,h1⟩ := adaptive_rounds h0 hm hm'
  exact project_stage h1 hp hz hg (by omega)

#print axioms extract_pair
end MIPStar.Connes.Accel
