import Connes.Phase3Small.DorySide
import Connes.Phase3Small.DoryProjection

namespace MIPStar.Connes.Phase3Small.Dory
open Square Crew Oar OarA Phase3Gap
open Tiller (turn03 turn12 turn21 turn30 reach13 reach31)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 16384
variable {d k : ℕ} {T X Y Z F : Rect d k} {ε a b c : ℝ}
  {P Q H : U d} {G U' V : U k}

theorem one (m : Step a X Y P G) :
    Square.Close a (Y*G.val) (P.val*X) := Square.Close.symm m

theorem two (m : Step a X Y P G) (q : Step b Z X Q U') :
    Square.Close (a+b) (Y*G.val*U'.val) ((P*Q).val*Z) := by
  have w := m.comp q
  rw [Step,R_mul] at w
  exact w.symm

theorem three (m : Step a X Y P G) (q : Step b Z X Q U') (r : Step c F Z H V) :
    Square.Close (a+b+c) (Y*G.val*U'.val*V.val) ((P*Q*H).val*F) := by
  have w := (m.comp q).comp r
  rw [Step,R_mul,R_mul] at w
  exact w.symm

variable (s : Attempt (page first) T ε) (safe : Safe s)
include safe

theorem d16_03 : Lane.Dir s 818 16 0 3 :=
  connect (p:=1) (l:=1) (r:=2) (by decide) (by decide) (by decide)
    (corner16 s safe 0) ((c10_01 s).flip 7 false e7_01.flip)
    (two ((c10_01 s).flip 7 false e7_01.flip) (Lane.first s 2 3 1 4 false e4_13.flip)) (one (Lane.first s 2 2 0 4 false e4_02.flip))
    (by push_cast; linarith)

theorem d16_12 : Lane.Dir s 818 16 1 2 :=
  connect (p:=0) (l:=0) (r:=3) (by decide) (by decide) (by decide)
    (corner16 s safe 1) (c10_01 s 7 false e7_01)
    (two (c10_01 s 7 false e7_01) (Lane.first s 2 2 0 4 false e4_02.flip)) (one (Lane.first s 2 3 1 4 false e4_13.flip))
    (by push_cast; linarith)

theorem d16_21 : Lane.Dir s 954 16 2 1 :=
  connect (p:=0) (l:=3) (r:=0) (by decide) (by decide) (by decide)
    (corner16 s safe 2) ((c10_23 s).flip 7 false e7_23.flip)
    (two ((c10_23 s).flip 7 false e7_23.flip) (Lane.first s 2 1 3 4 false e4_13)) (one (Lane.first s 2 0 2 4 false e4_02))
    (by push_cast; linarith)

theorem d16_30 : Lane.Dir s 954 16 3 0 :=
  connect (p:=1) (l:=2) (r:=1) (by decide) (by decide) (by decide)
    (corner16 s safe 3) (c10_23 s 7 false e7_23)
    (two (c10_23 s 7 false e7_23) (Lane.first s 2 0 2 4 false e4_02)) (one (Lane.first s 2 1 3 4 false e4_13))
    (by push_cast; linarith)

theorem d4_01 : Lane.Dir s 2308 4 0 1 :=
  connect (p:=0) (l:=3) (r:=2) (by decide) (by decide) (by decide)
    (low4 s safe (.inl rfl)) (turn30 s) (two (turn30 s) (reach13 s safe)) (three (turn30 s) (reach13 s safe) (turn21 s))
    (by push_cast; linarith)

theorem d4_10 : Lane.Dir s 2216 4 1 0 :=
  connect (p:=0) (l:=2) (r:=3) (by decide) (by decide) (by decide)
    (high4 s safe (.inl rfl)) (turn21 s) (two (reach31 s safe) (turn03 s)) (one (reach31 s safe))
    (by push_cast; linarith)

theorem d4_23 : Lane.Dir s 2308 4 2 3 :=
  connect (p:=1) (l:=1) (r:=0) (by decide) (by decide) (by decide)
    (low4 s safe (.inr rfl)) (turn12 s) (two (turn12 s) (reach31 s safe)) (three (turn12 s) (reach31 s safe) (turn03 s))
    (by push_cast; linarith)

theorem d4_32 : Lane.Dir s 2216 4 3 2 :=
  connect (p:=1) (l:=0) (r:=1) (by decide) (by decide) (by decide)
    (high4 s safe (.inr rfl)) (turn03 s) (two (reach13 s safe) (turn21 s)) (one (reach13 s safe))
    (by push_cast; linarith)

#print axioms d16_03
#print axioms d4_32
end
end MIPStar.Connes.Phase3Small.Dory
