import Connes.Phase3Gap.LaneSaberPaths
import Deprecated.Connes.Phase3Gap.LaneStart

/-! Declarations formerly in `Connes.Phase3Gap.LaneSaberPaths` that no main theorem uses. -/

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneSaber
open Square Win Saber
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem d3_10 : Lane.Dir s 28 3 1 0 :=
  Lane.via (by decide) e17_01.flip e17_02.flip
    (Lane.known (Lane.first s 1 1 2) e17_12)

theorem d5_23 : Lane.Dir s 28 5 2 3 :=
  Lane.via (by decide) e9_23 e9_13
    (Lane.known (Lane.first s 1 2 1) e9_12.flip)

theorem d5_32 : Lane.Dir s 28 5 3 2 :=
  Lane.via (by decide) e9_23.flip e9_02
    (Lane.known (Lane.first s 1 3 0) e9_03.flip)

theorem d16_12 : Lane.Dir s 28 16 1 2 :=
  Lane.via (by decide) e10_12 e10_02
    (Lane.known (Lane.first s 0 1 0) e10_01.flip)

theorem d3_01 : Lane.Dir s 43 3 0 1 :=
  Lane.via (by decide) e17_01 e17_12.flip
    (Lane.go (d19_02 s) e17_02)

theorem d16_21 : Lane.Dir s 43 16 2 1 :=
  Lane.via (by decide) e10_12.flip e10_01
    (Lane.go (d25_20 s) e10_02.flip)

theorem d26_31 : Lane.Dir s 76 26 3 1 :=
  Lane.via (by decide) e39_13.flip e39_01
    (Lane.go (d17_30 s) e39_03.flip)

theorem c9_01 : s.Cross 23 9 0 1 :=
  Lane.cross (d9_01 s) (d9_10 s) (by decide) (by decide)

theorem c5_23 : s.Cross 23 5 2 3 :=
  Lane.cross (d5_23 s) (d5_32 s) (by decide) (by decide)

theorem c3_01 : s.Cross 29 3 0 1 :=
  Lane.cross (d3_01 s) (d3_10 s) (by decide) (by decide)

theorem c24_02 : s.Cross 29 24 0 2 :=
  Lane.cross (d24_02 s) (d24_20 s) (by decide) (by decide)

theorem c16_12 : s.Cross 29 16 1 2 :=
  Lane.cross (d16_12 s) (d16_21 s) (by decide) (by decide)

theorem c26_13 : s.Cross 43 26 1 3 :=
  Lane.cross (d26_13 s) (d26_31 s) (by decide) (by decide)

end
end MIPStar.Connes.Phase3Gap.LaneSaber
