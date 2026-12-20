import Connes.GapFormal.Subsets
import Connes.GapFormal.Entropy

/-! Entropy on a uniform layer of subsets in paper/correl.tex. -/
noncomputable section
namespace MIPStar.GapFormal
open Finset
set_option maxHeartbeats 1200000

variable {n j : ℕ}

/-- Use concavity to bound the mean entropy on a layer (eq:correl). -/
lemma layer_entropy {f : Finset (Fin n) → ℝ} (hj : j ≤ n)
    (h : ∀ T, 0 ≤ f T) (hp : 0 < layer j f) :
    layer j (fun T => f T * (-Real.log (f T))) ≤ layer j f * (-Real.log (layer j f)) := by
  have hl : layer j (fun T => f T * (-Real.log (f T))) ≤
      layer j (fun T => layer j f - (Real.log (layer j f) + 1) * f T) := by
    apply layer_mono
    intro T _
    linarith only [scalar_tangent (h T) hp]
  rw [layer_sub, layer_const hj, layer_scale] at hl
  linarith only [hl]

end MIPStar.GapFormal
