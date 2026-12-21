import Connes.Phase3Gap.FastFoldPaths
import Deprecated.Connes.FocusWitness

/-! Declarations formerly in `Connes.Phase3Gap.FastFoldPaths` that no main theorem uses. -/

/-! Reprice the existing Fold65 axes with their individual costs. -/
namespace MIPStar.Connes.Phase3Gap.FastFold
open Square Win Crown Fold65
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem c30_12 : s.Cross 36 30 1 2 := Quick.joint
    (Quick.via_one (by decide) e44_12 e44_23.flip
      (Quick.first s 2 1 3) e44_13)
    (Quick.via_one (by decide) e44_12.flip e44_01
      (c38_02 s).flip e44_02.flip)
    (by decide) (by decide)

theorem c19_12 : s.Cross 47 19 1 2 := Quick.joint
    (Quick.via_one (by decide) e46_12 e46_02
      (Quick.first s 0 1 0) e46_01.flip)
    (Quick.via_one (by decide) e46_12.flip e46_13.flip
      (c6_23 s) e46_23)
    (by decide) (by decide)

end
end MIPStar.Connes.Phase3Gap.FastFold
