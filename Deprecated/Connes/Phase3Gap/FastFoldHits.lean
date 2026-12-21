import Connes.Phase3Gap.FastFoldHits
import Deprecated.Connes.Phase3Gap.FastFoldPaths

/-! Declarations formerly in `Connes.Phase3Gap.FastFoldHits` that no main theorem uses. -/

/-! Reprice the existing Fold65 axes with their individual costs. -/
namespace MIPStar.Connes.Phase3Gap.FastFold
open Square Win Crown Fold65
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem h20_03 : s.Hit ((29:ℕ)*ε) 20 20 0 3 false :=
  Quick.hit (c20_03 s) e20_03 (by decide)

theorem h44_12 : s.Hit ((46:ℕ)*ε) 44 30 1 2 false :=
  Quick.hit (c30_12 s) e44_12 (by decide)

theorem h46_12 : s.Hit ((57:ℕ)*ε) 46 19 1 2 false :=
  Quick.hit (c19_12 s) e46_12 (by decide)

end
end MIPStar.Connes.Phase3Gap.FastFold
