import Connes.Phase3Gap.LaneBraidPaths
import Deprecated.Connes.Phase3Gap.LaneStart

/-! Declarations formerly in `Connes.Phase3Gap.LaneBraidPaths` that no main theorem uses. -/

/-! Same Braid.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneBraid
open Square Win Braid.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem d4_32 : Lane.Dir s 28 4 3 2 :=
  Lane.via (by decide) e16_23.flip e16_02
    (Lane.known (Lane.first s 1 3 0) e16_03.flip)

theorem d7_10 : Lane.Dir s 28 7 1 0 :=
  Lane.via (by decide) e10_01.flip e10_02.flip
    (Lane.known (Lane.first s 1 1 2) e10_12)

theorem d13_03 : Lane.Dir s 28 13 0 3 :=
  Lane.via (by decide) e20_03 e20_13
    (Lane.known (Lane.first s 0 0 1) e20_01)

theorem d13_30 : Lane.Dir s 28 13 3 0 :=
  Lane.via (by decide) e20_03.flip e20_02.flip
    (Lane.known (Lane.first s 0 3 2) e20_23.flip)

theorem d16_12 : Lane.Dir s 28 16 1 2 :=
  Lane.via (by decide) e7_12 e7_23.flip
    (Lane.known (Lane.first s 2 1 3) e7_13)

theorem d16_21 : Lane.Dir s 28 16 2 1 :=
  Lane.via (by decide) e7_12.flip e7_01
    (Lane.known (Lane.first s 2 2 0) e7_02.flip)

theorem d19_30 : Lane.Dir s 28 19 3 0 :=
  Lane.via (by decide) e15_03.flip e15_01.flip
    (Lane.known (Lane.first s 2 3 1) e15_13.flip)

theorem d21_13 : Lane.Dir s 28 21 1 3 :=
  Lane.via (by decide) e20_13 e20_03
    (Lane.known (Lane.first s 0 1 0) e20_01.flip)

theorem d21_31 : Lane.Dir s 28 21 3 1 :=
  Lane.via (by decide) e20_13.flip e20_12.flip
    (Lane.known (Lane.first s 0 3 2) e20_23.flip)

theorem d24_13 : Lane.Dir s 28 24 1 3 :=
  Lane.via (by decide) e40_13 e40_03
    (Lane.known (Lane.first s 0 1 0) e40_01.flip)

theorem d4_23 : Lane.Dir s 43 4 2 3 :=
  Lane.via (by decide) e16_23 e16_03
    (Lane.go (d23_20 s) e16_02.flip)

theorem d7_01 : Lane.Dir s 43 7 0 1 :=
  Lane.via (by decide) e10_01 e10_12.flip
    (Lane.go (d25_02 s) e10_02)

theorem d24_31 : Lane.Dir s 43 24 3 1 :=
  Lane.via (by decide) e40_13.flip e40_12.flip
    (Lane.go (d9_32 s) e40_23.flip)

theorem c13_03 : s.Cross 23 13 0 3 :=
  Lane.cross (d13_03 s) (d13_30 s) (by decide) (by decide)

theorem c19_03 : s.Cross 23 19 0 3 :=
  Lane.cross (d19_03 s) (d19_30 s) (by decide) (by decide)

theorem c16_12 : s.Cross 23 16 1 2 :=
  Lane.cross (d16_12 s) (d16_21 s) (by decide) (by decide)

theorem c21_13 : s.Cross 23 21 1 3 :=
  Lane.cross (d21_13 s) (d21_31 s) (by decide) (by decide)

theorem c7_01 : s.Cross 29 7 0 1 :=
  Lane.cross (d7_01 s) (d7_10 s) (by decide) (by decide)

theorem c11_01 : s.Cross 29 11 0 1 :=
  Lane.cross (d11_01 s) (d11_10 s) (by decide) (by decide)

theorem c4_23 : s.Cross 29 4 2 3 :=
  Lane.cross (d4_23 s) (d4_32 s) (by decide) (by decide)

theorem c24_13 : s.Cross 29 24 1 3 :=
  Lane.cross (d24_13 s) (d24_31 s) (by decide) (by decide)

end
end MIPStar.Connes.Phase3Gap.LaneBraid
