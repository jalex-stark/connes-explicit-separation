import Connes.Phase3Gap.LaneSaberHits
import Deprecated.Connes.Phase3Gap.LaneSaberPaths

/-! Declarations formerly in `Connes.Phase3Gap.LaneSaberHits` that no main theorem uses. -/

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneSaber
open Square Win Saber
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem h4_02 : s.Hit ((34:ℕ)*ε) 4 24 0 2 false :=
  Quick.hit (c24_02 s) e4_02 (by decide)

theorem h9_23 : s.Hit ((33:ℕ)*ε) 9 5 2 3 false :=
  Quick.hit (c5_23 s) e9_23 (by decide)

theorem h10_12 : s.Hit ((39:ℕ)*ε) 10 16 1 2 false :=
  Quick.hit (c16_12 s) e10_12 (by decide)

theorem h13_01 : s.Hit ((28:ℕ)*ε) 13 9 0 1 false :=
  Quick.hit (c9_01 s) e13_01 (by decide)

theorem h17_01 : s.Hit ((34:ℕ)*ε) 17 3 0 1 false :=
  Quick.hit (c3_01 s) e17_01 (by decide)

theorem h22_01 : s.Hit ((28:ℕ)*ε) 22 9 0 1 false :=
  Quick.hit (c9_01 s) e22_01 (by decide)

theorem h22_02 : s.Hit ((34:ℕ)*ε) 22 24 0 2 false :=
  Quick.hit (c24_02 s) e22_02 (by decide)

theorem h23_03 : s.Hit ((28:ℕ)*ε) 23 11 0 3 false :=
  Quick.hit (c11_03 s) e23_03 (by decide)

theorem h23_02 : s.Hit ((67:ℕ)*ε) 23 23 0 2 false :=
  Quick.hit (c23_02 s) e23_02 (by decide)

theorem h24_03 : s.Hit ((28:ℕ)*ε) 24 11 0 3 false :=
  Quick.hit (c11_03 s) e24_03 (by decide)

theorem h24_13 : s.Hit ((39:ℕ)*ε) 24 24 1 3 false :=
  Quick.hit (c24_13 s) e24_13 (by decide)

theorem h25_01 : s.Hit ((28:ℕ)*ε) 25 8 0 1 false :=
  Quick.hit (c8_01 s) e25_01 (by decide)

theorem h25_02 : s.Hit ((28:ℕ)*ε) 25 19 0 2 false :=
  Quick.hit (c19_02 s) e25_02 (by decide)

theorem h26_01 : s.Hit ((85:ℕ)*ε) 26 6 0 1 false :=
  Quick.hit (c6_01 s) e26_01 (by decide)

theorem h27_02 : s.Hit ((67:ℕ)*ε) 27 23 0 2 false :=
  Quick.hit (c23_02 s) e27_02 (by decide)

theorem h27_03 : s.Hit ((42:ℕ)*ε) 27 17 0 3 false :=
  Quick.hit (c17_03 s) e27_03 (by decide)

theorem h27_13 : s.Hit ((39:ℕ)*ε) 27 24 1 3 false :=
  Quick.hit (c24_13 s) e27_13 (by decide)

theorem h28_12 : s.Hit ((33:ℕ)*ε) 28 13 1 2 false :=
  Quick.hit (c13_12 s) e28_12 (by decide)

theorem h28_02 : s.Hit ((67:ℕ)*ε) 28 28 0 2 false :=
  Quick.hit (c28_02 s) e28_02 (by decide)

theorem h29_01 : s.Hit ((34:ℕ)*ε) 29 3 0 1 false :=
  Quick.hit (c3_01 s) e29_01 (by decide)

theorem h29_02 : s.Hit ((34:ℕ)*ε) 29 24 0 2 false :=
  Quick.hit (c24_02 s) e29_02 (by decide)

theorem h30_02 : s.Hit ((34:ℕ)*ε) 30 24 0 2 false :=
  Quick.hit (c24_02 s) e30_02 (by decide)

theorem h30_03 : s.Hit ((96:ℕ)*ε) 30 18 0 3 false :=
  Quick.hit (c18_03 s) e30_03 (by decide)

theorem h31_03 : s.Hit ((96:ℕ)*ε) 31 18 0 3 false :=
  Quick.hit (c18_03 s) e31_03 (by decide)

theorem h31_01 : s.Hit ((85:ℕ)*ε) 31 6 0 1 false :=
  Quick.hit (c6_01 s) e31_01 (by decide)

theorem h32_02 : s.Hit ((34:ℕ)*ε) 32 24 0 2 false :=
  Quick.hit (c24_02 s) e32_02 (by decide)

theorem h32_13 : s.Hit ((39:ℕ)*ε) 32 24 1 3 false :=
  Quick.hit (c24_13 s) e32_13 (by decide)

theorem h33_13 : s.Hit ((49:ℕ)*ε) 33 20 1 3 false :=
  Quick.hit (c20_13 s) e33_13 (by decide)

theorem h33_12 : s.Hit ((33:ℕ)*ε) 33 13 1 2 false :=
  Quick.hit (c13_12 s) e33_12 (by decide)

theorem h33_23 : s.Hit ((43:ℕ)*ε) 33 7 2 3 false :=
  Quick.hit (c7_23 s) e33_23 (by decide)

theorem h34_01 : s.Hit ((28:ℕ)*ε) 34 8 0 1 false :=
  Quick.hit (c8_01 s) e34_01 (by decide)

theorem h34_02 : s.Hit ((67:ℕ)*ε) 34 23 0 2 false :=
  Quick.hit (c23_02 s) e34_02 (by decide)

theorem h35_13 : s.Hit ((39:ℕ)*ε) 35 22 1 3 false :=
  Quick.hit (c22_13 s) e35_13 (by decide)

theorem h35_03 : s.Hit ((28:ℕ)*ε) 35 12 0 3 false :=
  Quick.hit (c12_03 s) e35_03 (by decide)

theorem h36_01 : s.Hit ((28:ℕ)*ε) 36 9 0 1 false :=
  Quick.hit (c9_01 s) e36_01 (by decide)

theorem h36_02 : s.Hit ((56:ℕ)*ε) 36 20 0 2 false :=
  Quick.hit (c20_02 s) e36_02 (by decide)

theorem h37_03 : s.Hit ((42:ℕ)*ε) 37 17 0 3 false :=
  Quick.hit (c17_03 s) e37_03 (by decide)

theorem h37_02 : s.Hit ((28:ℕ)*ε) 37 25 0 2 false :=
  Quick.hit (c25_02 s) e37_02 (by decide)

theorem h38_13 : s.Hit ((33:ℕ)*ε) 38 21 1 3 false :=
  Quick.hit (c21_13 s) e38_13 (by decide)

theorem h38_03 : s.Hit ((28:ℕ)*ε) 38 14 0 3 false :=
  Quick.hit (c14_03 s) e38_03 (by decide)

theorem h39_03 : s.Hit ((42:ℕ)*ε) 39 17 0 3 false :=
  Quick.hit (c17_03 s) e39_03 (by decide)

theorem h39_13 : s.Hit ((53:ℕ)*ε) 39 26 1 3 false :=
  Quick.hit (c26_13 s) e39_13 (by decide)

theorem h40_12 : s.Hit ((92:ℕ)*ε) 40 15 1 2 false :=
  Quick.hit (c15_12 s) e40_12 (by decide)

theorem h41_13 : s.Hit ((53:ℕ)*ε) 41 26 1 3 false :=
  Quick.hit (c26_13 s) e41_13 (by decide)

theorem h41_12 : s.Hit ((92:ℕ)*ε) 41 15 1 2 false :=
  Quick.hit (c15_12 s) e41_12 (by decide)

theorem h42_03 : s.Hit ((34:ℕ)*ε) 42 16 0 3 false :=
  Quick.hit (c16_03 s) e42_03 (by decide)

theorem h42_23 : s.Hit ((33:ℕ)*ε) 42 5 2 3 false :=
  Quick.hit (c5_23 s) e42_23 (by decide)

theorem h42_12 : s.Hit ((39:ℕ)*ε) 42 16 1 2 false :=
  Quick.hit (c16_12 s) e42_12 (by decide)

theorem h42_13 : s.Hit ((43:ℕ)*ε) 42 25 1 3 false :=
  Quick.hit (c25_13 s) e42_13 (by decide)

theorem h43_12 : s.Hit ((92:ℕ)*ε) 43 15 1 2 false :=
  Quick.hit (c15_12 s) e43_12 (by decide)

theorem h43_02 : s.Hit ((34:ℕ)*ε) 43 22 0 2 false :=
  Quick.hit (c22_02 s) e43_02 (by decide)

theorem h44_13 : s.Hit ((33:ℕ)*ε) 44 21 1 3 false :=
  Quick.hit (c21_13 s) e44_13 (by decide)

theorem h44_12 : s.Hit ((33:ℕ)*ε) 44 13 1 2 false :=
  Quick.hit (c13_12 s) e44_12 (by decide)

theorem h45_13 : s.Hit ((96:ℕ)*ε) 45 27 1 3 false :=
  Quick.hit (c27_13 s) e45_13 (by decide)

theorem h46_23 : s.Hit ((100:ℕ)*ε) 46 4 2 3 false :=
  Quick.hit (c4_23 s) e46_23 (by decide)

theorem h46_13 : s.Hit ((49:ℕ)*ε) 46 20 1 3 false :=
  Quick.hit (c20_13 s) e46_13 (by decide)

theorem h47_13 : s.Hit ((96:ℕ)*ε) 47 27 1 3 false :=
  Quick.hit (c27_13 s) e47_13 (by decide)

theorem h47_12 : s.Hit ((92:ℕ)*ε) 47 15 1 2 false :=
  Quick.hit (c15_12 s) e47_12 (by decide)

theorem h48_12 : s.Hit ((113:ℕ)*ε) 48 10 1 2 false :=
  Quick.hit (c10_12 s) e48_12 (by decide)

end
end MIPStar.Connes.Phase3Gap.LaneSaber
