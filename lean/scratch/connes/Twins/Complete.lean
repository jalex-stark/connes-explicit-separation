import scratch.connes.Twins.Final
import scratch.connes.Cover.Final

/-! FINITE2 §§3–5, from the small original defect to a smoothed and
pruned family. The two conclusions share all witnesses. -/

namespace MIPStar.Connes.Twins

open AltPort Stack Cover

variable {d h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

theorem exists_smooth_pruned (hready : Crown.Ready U ((1 / 2 : ℝ)^4550)) :
    ∃ (n : ℕ) (C : OverlapCover U n) (m : ℕ) (R : Pruned C m),
      Smooth d R.W ∧ NormalSmooth R.W := by
  obtain ⟨F, hF, htrace, hc⟩ := hready
  obtain ⟨n, ⟨C⟩⟩ := exists_overlapCover U F htrace hc
  obtain ⟨m, _, ⟨R⟩⟩ := exists_pruned C
  have hs := transfer R ⟨F, hF, htrace, hc⟩
  exact ⟨n, C, m, R, hs, normalize_pruned R hs⟩

#print axioms exists_smooth_pruned

end MIPStar.Connes.Twins
