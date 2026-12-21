import Connes.Phase3Gap.LaneBraidHits
import Deprecated.Connes.Phase3Gap.LaneBraidPaths

/-! Declarations formerly in `Connes.Phase3Gap.LaneBraidHits` that no main theorem uses. -/

/-! Same Braid.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneBraid
open Square Win Braid.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem h7_12 : s.Hit ((33:ℕ)*ε) 7 16 1 2 false :=
  Quick.hit (c16_12 s) e7_12 (by decide)

theorem h10_01 : s.Hit ((34:ℕ)*ε) 10 7 0 1 false :=
  Quick.hit (c7_01 s) e10_01 (by decide)

theorem h11_01 : s.Hit ((34:ℕ)*ε) 11 11 0 1 false :=
  Quick.hit (c11_01 s) e11_01 (by decide)

theorem h15_03 : s.Hit ((28:ℕ)*ε) 15 19 0 3 false :=
  Quick.hit (c19_03 s) e15_03 (by decide)

theorem h16_23 : s.Hit ((39:ℕ)*ε) 16 4 2 3 false :=
  Quick.hit (c4_23 s) e16_23 (by decide)

theorem h20_03 : s.Hit ((28:ℕ)*ε) 20 13 0 3 false :=
  Quick.hit (c13_03 s) e20_03 (by decide)

theorem h20_13 : s.Hit ((33:ℕ)*ε) 20 21 1 3 false :=
  Quick.hit (c21_13 s) e20_13 (by decide)

theorem h22_03 : s.Hit ((28:ℕ)*ε) 22 19 0 3 false :=
  Quick.hit (c19_03 s) e22_03 (by decide)

theorem h23_01 : s.Hit ((28:ℕ)*ε) 23 5 0 1 false :=
  Quick.hit (c5_01 s) e23_01 (by decide)

theorem h23_13 : s.Hit ((67:ℕ)*ε) 23 27 1 3 false :=
  Quick.hit (c27_13 s) e23_13 (by decide)

theorem h24_01 : s.Hit ((28:ℕ)*ε) 24 5 0 1 false :=
  Quick.hit (c5_01 s) e24_01 (by decide)

theorem h24_13 : s.Hit ((67:ℕ)*ε) 24 22 1 3 false :=
  Quick.hit (c22_13 s) e24_13 (by decide)

theorem h25_01 : s.Hit ((108:ℕ)*ε) 25 6 0 1 false :=
  Quick.hit (c6_01 s) e25_01 (by decide)

theorem h25_13 : s.Hit ((33:ℕ)*ε) 25 21 1 3 false :=
  Quick.hit (c21_13 s) e25_13 (by decide)

theorem h26_01 : s.Hit ((34:ℕ)*ε) 26 9 0 1 false :=
  Quick.hit (c9_01 s) e26_01 (by decide)

theorem h27_13 : s.Hit ((39:ℕ)*ε) 27 28 1 3 false :=
  Quick.hit (c28_13 s) e27_13 (by decide)

theorem h27_03 : s.Hit ((34:ℕ)*ε) 27 14 0 3 false :=
  Quick.hit (c14_03 s) e27_03 (by decide)

theorem h28_01 : s.Hit ((34:ℕ)*ε) 28 7 0 1 false :=
  Quick.hit (c7_01 s) e28_01 (by decide)

theorem h28_03 : s.Hit ((28:ℕ)*ε) 28 15 0 3 false :=
  Quick.hit (c15_03 s) e28_03 (by decide)

theorem h29_03 : s.Hit ((28:ℕ)*ε) 29 13 0 3 false :=
  Quick.hit (c13_03 s) e29_03 (by decide)

theorem h29_02 : s.Hit ((34:ℕ)*ε) 29 28 0 2 false :=
  Quick.hit (c28_02 s) e29_02 (by decide)

theorem h30_02 : s.Hit ((34:ℕ)*ε) 30 28 0 2 false :=
  Quick.hit (c28_02 s) e30_02 (by decide)

theorem h30_01 : s.Hit ((96:ℕ)*ε) 30 3 0 1 false :=
  Quick.hit (c3_01 s) e30_01 (by decide)

theorem h31_12 : s.Hit ((33:ℕ)*ε) 31 13 1 2 false :=
  Quick.hit (c13_12 s) e31_12 (by decide)

theorem h31_01 : s.Hit ((96:ℕ)*ε) 31 3 0 1 false :=
  Quick.hit (c3_01 s) e31_01 (by decide)

theorem h32_23 : s.Hit ((39:ℕ)*ε) 32 9 2 3 false :=
  Quick.hit (c9_23 s) e32_23 (by decide)

theorem h34_23 : s.Hit ((39:ℕ)*ε) 34 4 2 3 false :=
  Quick.hit (c4_23 s) e34_23 (by decide)

theorem h34_12 : s.Hit ((33:ℕ)*ε) 34 15 1 2 false :=
  Quick.hit (c15_12 s) e34_12 (by decide)

theorem h35_01 : s.Hit ((108:ℕ)*ε) 35 6 0 1 false :=
  Quick.hit (c6_01 s) e35_01 (by decide)

theorem h35_13 : s.Hit ((67:ℕ)*ε) 35 27 1 3 false :=
  Quick.hit (c27_13 s) e35_13 (by decide)

theorem h36_02 : s.Hit ((28:ℕ)*ε) 36 26 0 2 false :=
  Quick.hit (c26_02 s) e36_02 (by decide)

theorem h36_01 : s.Hit ((108:ℕ)*ε) 36 6 0 1 false :=
  Quick.hit (c6_01 s) e36_01 (by decide)

theorem h37_01 : s.Hit ((28:ℕ)*ε) 37 5 0 1 false :=
  Quick.hit (c5_01 s) e37_01 (by decide)

theorem h38_01 : s.Hit ((28:ℕ)*ε) 38 10 0 1 false :=
  Quick.hit (c10_01 s) e38_01 (by decide)

theorem h38_12 : s.Hit ((33:ℕ)*ε) 38 17 1 2 false :=
  Quick.hit (c17_12 s) e38_12 (by decide)

theorem h39_12 : s.Hit ((33:ℕ)*ε) 39 16 1 2 false :=
  Quick.hit (c16_12 s) e39_12 (by decide)

theorem h39_13 : s.Hit ((39:ℕ)*ε) 39 28 1 3 false :=
  Quick.hit (c28_13 s) e39_13 (by decide)

theorem h40_03 : s.Hit ((34:ℕ)*ε) 40 14 0 3 false :=
  Quick.hit (c14_03 s) e40_03 (by decide)

theorem h40_13 : s.Hit ((39:ℕ)*ε) 40 24 1 3 false :=
  Quick.hit (c24_13 s) e40_13 (by decide)

theorem h41_13 : s.Hit ((33:ℕ)*ε) 41 30 1 3 false :=
  Quick.hit (c30_13 s) e41_13 (by decide)

theorem h41_12 : s.Hit ((33:ℕ)*ε) 41 16 1 2 false :=
  Quick.hit (c16_12 s) e41_12 (by decide)

theorem h42_13 : s.Hit ((39:ℕ)*ε) 42 24 1 3 false :=
  Quick.hit (c24_13 s) e42_13 (by decide)

theorem h42_12 : s.Hit ((54:ℕ)*ε) 42 18 1 2 false :=
  Quick.hit (c18_12 s) e42_12 (by decide)

theorem h43_12 : s.Hit ((54:ℕ)*ε) 43 18 1 2 false :=
  Quick.hit (c18_12 s) e43_12 (by decide)

theorem h43_01 : s.Hit ((34:ℕ)*ε) 43 11 0 1 false :=
  Quick.hit (c11_01 s) e43_01 (by decide)

theorem h43_02 : s.Hit ((38:ℕ)*ε) 43 30 0 2 false :=
  Quick.hit (c30_02 s) e43_02 (by decide)

theorem h44_01 : s.Hit ((28:ℕ)*ε) 44 10 0 1 false :=
  Quick.hit (c10_01 s) e44_01 (by decide)

theorem h44_02 : s.Hit ((28:ℕ)*ε) 44 26 0 2 false :=
  Quick.hit (c26_02 s) e44_02 (by decide)

theorem h45_01 : s.Hit ((34:ℕ)*ε) 45 11 0 1 false :=
  Quick.hit (c11_01 s) e45_01 (by decide)

theorem h46_23 : s.Hit ((39:ℕ)*ε) 46 7 2 3 false :=
  Quick.hit (c7_23 s) e46_23 (by decide)

theorem h47_02 : s.Hit ((96:ℕ)*ε) 47 29 0 2 false :=
  Quick.hit (c29_02 s) e47_02 (by decide)

theorem h47_23 : s.Hit ((39:ℕ)*ε) 47 4 2 3 false :=
  Quick.hit (c4_23 s) e47_23 (by decide)

theorem h48_01 : s.Hit ((28:ℕ)*ε) 48 10 0 1 false :=
  Quick.hit (c10_01 s) e48_01 (by decide)

theorem h48_13 : s.Hit ((67:ℕ)*ε) 48 22 1 3 false :=
  Quick.hit (c22_13 s) e48_13 (by decide)

theorem h49_13 : s.Hit ((67:ℕ)*ε) 49 22 1 3 false :=
  Quick.hit (c22_13 s) e49_13 (by decide)

theorem h49_01 : s.Hit ((108:ℕ)*ε) 49 6 0 1 false :=
  Quick.hit (c6_01 s) e49_01 (by decide)

end
end MIPStar.Connes.Phase3Gap.LaneBraid
