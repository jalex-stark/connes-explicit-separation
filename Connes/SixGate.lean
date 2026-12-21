import Connes.Weighted.Project
import Connes.Weighted.Repeat
import Connes.Weighted.Weight
import Connes.CrownWitness

/-! RELATIVE §4. The split cut accepts exactly the signed certificate
already extracted from the finite strategy. The norm excludes zero size. -/
namespace MIPStar.Connes.Weighted

open Crown AltPort
noncomputable section

theorem rows_ne {d k : ℕ} {T : Matrix (Fin d) (Fin k) ℂ} (h : rectHSNorm 1 T = 1) :
    NeZero d := by
  refine ⟨fun e => ?_⟩
  subst d
  have f : T = 0 := by ext i; exact Fin.elim0 i
  simp [f] at h

end
end MIPStar.Connes.Weighted
