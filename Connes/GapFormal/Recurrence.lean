import Connes.GapFormal.Subsets
import Connes.GapFormal.Readout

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

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (S : Play n X Y A B ι κ)

/-- Survival on any set is a nonnegative sum of outcome probabilities (thm:rate). -/
lemma survive_nn (G : Game X Y A B) (T : Finset (Fin n)) : 0 ≤ survive G S T :=
  ((G.pow n).winProb_nonneg S.corr_isProb).trans
    ((survive_all G S).symm.le.trans (survive_mono G S (subset_univ T)))
end MIPStar.GapFormal
