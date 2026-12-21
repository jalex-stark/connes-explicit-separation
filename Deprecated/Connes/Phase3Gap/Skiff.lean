import Deprecated.Connes.Phase3Gap.SkiffBase
import Deprecated.Connes.Phase3Gap.BayRecover

/-! Declarations formerly in `Connes.Phase3Gap.Skiff` that no main theorem uses. -/

/-! Apply a conditional report to columns of a payload after compressing
the rows. The commuting strategy keeps the same copy questions. In
finite dimensions an adjoint exchanges the players in the error test. -/
namespace MIPStar.Connes.Phase3Gap.Skiff
open Square Matrix AltPort Weft Bay
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

variable {c : Play n m} {s : Code m n}

def back (u : Weft.Trial (dual c) T ε) : Weft.Trial c Tᴴ ε where
  P := u.Q
  Q := u.P
  pos := u.pos
  test x y h a b e := by
    rw [swap]
    exact u.test y x (selected.mpr h) b a e

open Crown in
theorem forces {b : ℕ} (h : valid (dual c) s) (f : Point.Forces c b) :
    Point.Forces (game c s) (b+7) := by
  intro d k r T ε u ht he
  have g : Point.Forces (dual c) b := by
    intro d' k' r' Y η v hy t
    exact f (back v) (by rwa [size,rectHSNorm_conjTranspose]) t
  exact Bay.forces h g (face u) (by rwa [size,rectHSNorm_conjTranspose]) he

end
end MIPStar.Connes.Phase3Gap.Skiff
