import Connes.Phase3Gap.FastFoldLinks
import Deprecated.Connes.Phase3Gap.FastFoldHits

/-! Declarations formerly in `Connes.Phase3Gap.FastFoldLinks` that no main theorem uses. -/

/-! Reprice the existing Fold65 axes with their individual costs. -/
namespace MIPStar.Connes.Phase3Gap.FastFold
open Square Win Crown Fold65
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem r20_03 : s.Rep ε 126 20 0 3 (letters s 19) :=
  Quick.right (r15_01 s) (h20_01 s) (h20_03 s)
    (Quick.clear s (z := 2) e20_13.flip)

theorem r19_12 : s.Rep ε 176 19 2 1 (letters s 23) :=
  Quick.right (r33_02 s) (h46_02 s).flip (h46_12 s).flip
    (Quick.clear s (z := 0) e46_01.flip)

theorem r30_12 : s.Rep ε 129 30 1 2 (letters s 8) :=
  Quick.left (r4_23 s) (h44_23 s).flip (h44_12 s)
    (Quick.clear s (z := 2) e44_13)

end
end MIPStar.Connes.Phase3Gap.FastFold
