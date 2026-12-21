import Deprecated.Connes.Phase3Gap.LoomGameBase
import Deprecated.Connes.Phase3Gap.GlideRecover

namespace MIPStar.Connes.Phase3Gap.Loom
theorem glide {C : ℝ} {z : ℕ} (h : Point.Reading Saber.table C) (e : 9*C ≤ 8*2^z) :
    Point.Forces LoomBoard.board z :=
  Glide.forces LoomBoard.valid LoomBoard.ready h e

end MIPStar.Connes.Phase3Gap.Loom
