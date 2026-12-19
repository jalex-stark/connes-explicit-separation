import Connes.Phase3Gap.Spoke
import Connes.Phase3Gap.Combine

/-! The chord proof uses a much shorter reduction than the nested
commutator. Preserve the individual costs through both lifts. -/
namespace MIPStar.Connes.Phase3Gap.Spoke
open Square Crest Panels
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k} {G : Type} [Group G]
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

structure Half (R : ℕ → G → G → Prop) (X : Fin 24 → G) (j : G) : Prop where
  c5 : R 143454 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c9 : R 2952942 ((X 1) * (X 1) * (X 1)) 1
  c12 : R 4001 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c13 : R 3115770 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c15 : R 4001 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c16 : R 131281 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c17 : R 4001 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c18 : R 1582730 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c23 : R 6267 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c33 : R 4001 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c34 : R 39867 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c35 : R 5623 ((X 7) * (X 8) * (X 21)⁻¹) 1

structure Full (R : ℕ → G → G → Prop) (X : Fin 24 → G) (j : G) : Prop where
  c5 : R 248470 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c9 : R 5114646 ((X 1) * (X 1) * (X 1)) 1
  c12 : R 6930 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c13 : R 5396672 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c15 : R 6930 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c16 : R 227386 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c17 : R 6930 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c18 : R 2741369 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c23 : R 10855 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c33 : R 6930 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c34 : R 69052 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c35 : R 9740 ((X 7) * (X 8) * (X 21)⁻¹) 1

section
open Arch
theorem half {X : Fin 20 → U d} (p : 0 ≤ η)
    (h : Combine.Combined (Bound Z η) (BlockBias.Saber.restore X) (-1)) :
    Half (Bound (state Z) η) (reflect (BlockBias.Saber.restore X)) (-1) := by
  let Y := BlockBias.Saber.restore X
  constructor
  · change Bound (state Z) η 143454 ((move Y 0 1) * (move Y 0 2) * (move Y 0 1)⁻¹ * (move Y 0 7)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=101437) (b:=101437) p (by decide) ?_ ?_
    · exact h.c10
    · exact h.c11
  · change Bound (state Z) η 2952942 ((move Y 0 1) * (move Y 0 1) * (move Y 0 1)) 1
    simp only [Arch.move,pulse_mul]
    refine twoOne (a:=2088045) (b:=2088045) p (by decide) ?_ ?_
    · exact h.c18
    · exact h.c19
  · change Bound (state Z) η 4001 ((move Y 0 4) * (move Y 0 0) * (move Y 0 4)⁻¹ * (move Y 0 19)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=2829) (b:=2829) p (by decide) ?_ ?_
    · exact h.c24
    · exact h.c25
  · change Bound (state Z) η 3115770 ((move Y 0 11)⁻¹ * (move Y 0 0) * (move Y 0 11) * (move Y 0 0)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=2203182) (b:=2203182) p (by decide) ?_ ?_
    · exact h.c26
    · exact h.c27
  · change Bound (state Z) η 4001 ((move Y 0 7) * (move Y 0 2) * (move Y 0 7)⁻¹ * (move Y 0 20)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=2829) (b:=2829) p (by decide) ?_ ?_
    · exact h.c30
    · exact h.c31
  · change Bound (state Z) η 131281 ((move Y 0 8)⁻¹ * (move Y 0 2) * (move Y 0 8) * (move Y 0 2)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=92829) (b:=92829) p (by decide) ?_ ?_
    · exact h.c32
    · exact h.c33
  · change Bound (state Z) η 4001 ((move Y 0 1) * (move Y 0 8) * (move Y 0 1)⁻¹ * (move Y 0 9)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=2829) (b:=2829) p (by decide) ?_ ?_
    · exact h.c34
    · exact h.c35
  · change Bound (state Z) η 1582730 ((move Y 0 9) * (move Y 0 8) * (move Y 0 9)⁻¹ * (move Y 0 21)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=1119159) (b:=1119159) p (by decide) ?_ ?_
    · exact h.c36
    · exact h.c37
  · change Bound (state Z) η 6267 ((move Y 0 7) * (move Y 0 5) * (move Y 0 7)⁻¹ * (move Y 0 5)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=4431) (b:=4431) p (by decide) ?_ ?_
    · exact h.c46
    · exact h.c47
  · change Bound (state Z) η 4001 ((move Y 0 11)⁻¹ * (move Y 0 0) * (move Y 0 19)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=2829) (b:=2829) p (by decide) ?_ ?_
    · exact h.c66
    · exact h.c67
  · change Bound (state Z) η 39867 ((move Y 0 8)⁻¹ * (move Y 0 2) * (move Y 0 20)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=28190) (b:=28190) p (by decide) ?_ ?_
    · exact h.c68
    · exact h.c69
  · change Bound (state Z) η 5623 ((move Y 0 7) * (move Y 0 8) * (move Y 0 21)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    refine twoOne (a:=3976) (b:=3976) p (by decide) ?_ ?_
    · exact h.c70
    · exact h.c71
end

section
open Narrow
theorem full {X : Fin 24 → U d} (p : 0 ≤ η)
    (h : Half (Bound Z η) X (-1)) :
    Full (Bound (state Z) η) (tripleX X) (-1) := by
  constructor
  · change Bound (state Z) η 248470 ((still (X 1)) * (still (X 2)) * (still (X 1))⁻¹ * (still (X 7))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=143454) (b:=143454) (c:=143454) (f:=fun _ => _) p (by decide)
      h.c5 h.c5 h.c5
  · change Bound (state Z) η 5114646 ((still (X 1)) * (still (X 1)) * (still (X 1))) 1
    simp only [still_mul]
    exact threeOne (a:=2952942) (b:=2952942) (c:=2952942) (f:=fun _ => _) p (by decide)
      h.c9 h.c9 h.c9
  · change Bound (state Z) η 6930 ((still (X 4)) * (still (X 0)) * (still (X 4))⁻¹ * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=4001) (b:=4001) (c:=4001) (f:=fun _ => _) p (by decide)
      h.c12 h.c12 h.c12
  · change Bound (state Z) η 5396672 ((still (X 11))⁻¹ * (still (X 0)) * (still (X 11)) * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=3115770) (b:=3115770) (c:=3115770) (f:=fun _ => _) p (by decide)
      h.c13 h.c13 h.c13
  · change Bound (state Z) η 6930 ((still (X 7)) * (still (X 2)) * (still (X 7))⁻¹ * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=4001) (b:=4001) (c:=4001) (f:=fun _ => _) p (by decide)
      h.c15 h.c15 h.c15
  · change Bound (state Z) η 227386 ((still (X 8))⁻¹ * (still (X 2)) * (still (X 8)) * (still (X 2))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=131281) (b:=131281) (c:=131281) (f:=fun _ => _) p (by decide)
      h.c16 h.c16 h.c16
  · change Bound (state Z) η 6930 ((still (X 1)) * (still (X 8)) * (still (X 1))⁻¹ * (still (X 9))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=4001) (b:=4001) (c:=4001) (f:=fun _ => _) p (by decide)
      h.c17 h.c17 h.c17
  · change Bound (state Z) η 2741369 ((still (X 9)) * (still (X 8)) * (still (X 9))⁻¹ * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=1582730) (b:=1582730) (c:=1582730) (f:=fun _ => _) p (by decide)
      h.c18 h.c18 h.c18
  · change Bound (state Z) η 10855 ((still (X 7)) * (still (X 5)) * (still (X 7))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=6267) (b:=6267) (c:=6267) (f:=fun _ => _) p (by decide)
      h.c23 h.c23 h.c23
  · change Bound (state Z) η 6930 ((still (X 11))⁻¹ * (still (X 0)) * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=4001) (b:=4001) (c:=4001) (f:=fun _ => _) p (by decide)
      h.c33 h.c33 h.c33
  · change Bound (state Z) η 69052 ((still (X 8))⁻¹ * (still (X 2)) * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=39867) (b:=39867) (c:=39867) (f:=fun _ => _) p (by decide)
      h.c34 h.c34 h.c34
  · change Bound (state Z) η 9740 ((still (X 7)) * (still (X 8)) * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact threeOne (a:=5623) (b:=5623) (c:=5623) (f:=fun _ => _) p (by decide)
      h.c35 h.c35 h.c35
end

#print axioms half
#print axioms full
end
end MIPStar.Connes.Phase3Gap.Spoke
