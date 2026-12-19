import Connes.Phase3Gap.Fare
import Connes.Phase3Wing.RushWing

/-! Reuse the signed reductions with the sum of the actual generator
costs on each conjugating word. All subsequent bounds are kernel checked. -/
namespace MIPStar.Connes.Phase3Wing.WispFlags
open Phase3Gap
open Square Crest Twine Fare
open Fuse (digits)
noncomputable section
set_option maxRecDepth 32768

/-- Keep the word identity and its numeric charge as separate obligations. -/
theorem charged {G : Type} [Group G] {X : Fin 20 → G} (B : Book X RushWing.fee)
    {u w : Fuse.Code 20} {f : Bool} {a b : ℕ} (z : Fuse.Code 20) (x : B.Cell u f a)
    (e : Fuse.clean (z++u++Fuse.back z) = Fuse.clean w)
    (c : a+2*fare RushWing.fee z = b) : B.Cell w f b := by
  subst b
  exact B.act z x e

variable {G : Type} [Group G]

structure Large (R : ℕ → G → G → Prop) (X : Fin 48 → G) (j : G) : Prop where
  c0 : R 89583 ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R 84245 ((X 27) * (X 24) * (X 27)⁻¹ * (X 28)⁻¹) 1
  c2 : R 22326 ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c3 : R 19860 ((X 27) * (X 28) * (X 27)⁻¹ * (X 29)⁻¹) 1
  c4 : R 0 ((X 3) * (X 10) * (X 27)⁻¹ * (X 10)⁻¹) 1
  c5 : R 0 ((X 27) * (X 34) * (X 3)⁻¹ * (X 34)⁻¹) 1
  c6 : R 62090 ((X 10) * (X 41) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c7 : R 62148 ((X 34) * (X 17) * (X 34)⁻¹ * (X 41)⁻¹) 1
  c8 : R 1971 ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c9 : R 1971 ((X 25) * (X 29) * (X 25)⁻¹ * (X 30)⁻¹) 1
  c10 : R 2559 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c11 : R 2559 ((X 25) * (X 26) * (X 25)⁻¹ * (X 31)⁻¹) 1
  c12 : R 304469 ((X 17) * (X 17) * (X 17) * (X 0)⁻¹) 1
  c13 : R 304469 ((X 41) * (X 41) * (X 41) * (X 24)⁻¹) 1
  c14 : R 0 ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c15 : R 0 ((X 24) * (X 24) * (X 24) * (X 42)⁻¹) 1
  c16 : R 65982 ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c17 : R 65982 ((X 42) * (X 42) * (X 41) * (X 25)⁻¹) 1
  c18 : R 2403 ((X 1) * (X 1) * (X 1)) 1
  c19 : R 2403 ((X 25) * (X 25) * (X 25)) 1
  c20 : R 14594 ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c21 : R 14594 ((X 25) * (X 28) * (X 25)⁻¹ * (X 28)⁻¹) 1
  c22 : R 12064 ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c23 : R 12064 ((X 29) * (X 30) * (X 29)⁻¹ * (X 30)⁻¹) 1
  c24 : R 0 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c25 : R 0 ((X 28) * (X 24) * (X 28)⁻¹ * (X 43)⁻¹) 1
  c26 : R 418552 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c27 : R 418552 ((X 35)⁻¹ * (X 24) * (X 35) * (X 24)⁻¹) 1
  c28 : R 362058 ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c29 : R 362058 ((X 35) * (X 28) * (X 35)⁻¹ * (X 28)⁻¹) 1
  c30 : R 0 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c31 : R 0 ((X 31) * (X 26) * (X 31)⁻¹ * (X 44)⁻¹) 1
  c32 : R 4922 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c33 : R 4922 ((X 32)⁻¹ * (X 26) * (X 32) * (X 26)⁻¹) 1
  c34 : R 0 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c35 : R 0 ((X 25) * (X 32) * (X 25)⁻¹ * (X 33)⁻¹) 1
  c36 : R 38632 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c37 : R 38632 ((X 33) * (X 32) * (X 33)⁻¹ * (X 45)⁻¹) 1
  c38 : R 1836 ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c39 : R 1836 ((X 31) * (X 32) * (X 31)⁻¹ * (X 32)⁻¹) 1
  c40 : R 72090 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c41 : R 72090 ((X 26) * (X 24) * (X 26)⁻¹ * (X 24)⁻¹) 1
  c42 : R 4080 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c43 : R 4080 ((X 26) * (X 28) * (X 26)⁻¹ * (X 28)⁻¹) 1
  c44 : R 2110 ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c45 : R 2110 ((X 26) * (X 29) * (X 26)⁻¹ * (X 29)⁻¹) 1
  c46 : R 9584 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c47 : R 9584 ((X 31) * (X 29) * (X 31)⁻¹ * (X 29)⁻¹) 1
  c48 : R 0 ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c49 : R 0 ((X 26) * (X 30) * (X 26)⁻¹ * (X 39)⁻¹) 1
  c50 : R 205782 ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c51 : R 180868 ((X 27)⁻¹ * (X 35) * (X 27) * (X 36)⁻¹) 1
  c52 : R 0 ((X 6) * (X 4) * (X 23)⁻¹) 1
  c53 : R 0 ((X 30) * (X 28) * (X 47)⁻¹) 1
  c54 : R 20187 ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c55 : R 20187 ((X 28) * (X 30) * (X 47)⁻¹ * (X 37)⁻¹) 1
  c56 : R 0 ((X 13) * (X 12) * (X 22)⁻¹) 1
  c57 : R 0 ((X 37) * (X 36) * (X 46)⁻¹) 1
  c58 : R 310123 ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c59 : R 310123 ((X 36) * (X 37) * (X 46)⁻¹ * (X 39)⁻¹) 1
  c60 : R 0 ((X 2) * (X 10) * (X 26)⁻¹ * (X 14)⁻¹) 1
  c61 : R 0 ((X 26) * (X 34) * (X 2)⁻¹ * (X 38)⁻¹) 1
  c62 : R 0 ((X 6) * (X 14) * (X 30)⁻¹ * (X 16)⁻¹) 1
  c63 : R 0 ((X 30) * (X 38) * (X 6)⁻¹ * (X 40)⁻¹) 1
  c64 : R 15766 ((X 16) * (X 38) * (X 40)⁻¹ * (X 14)⁻¹) j
  c65 : R 17240 ((X 40) * (X 14) * (X 16)⁻¹ * (X 38)⁻¹) j
  c66 : R 0 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c67 : R 0 ((X 35)⁻¹ * (X 24) * (X 43)⁻¹) 1
  c68 : R 3668 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c69 : R 3668 ((X 32)⁻¹ * (X 26) * (X 44)⁻¹) 1
  c70 : R 502 ((X 7) * (X 8) * (X 21)⁻¹) 1
  c71 : R 502 ((X 31) * (X 32) * (X 45)⁻¹) 1
  c72 : R 0 ((X 3) * (X 3) * (X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 10)⁻¹) 1
  c73 : R 0 ((X 27) * (X 27) * (X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 34)⁻¹) 1
  c74 : R 39177 ((X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 24) * (X 27) * (X 27) * (X 10)⁻¹ * (X 4)⁻¹) 1
  c75 : R 30409 ((X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 0) * (X 3) * (X 3) * (X 34)⁻¹ * (X 28)⁻¹) 1
  c76 : R 102888 ((X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 28) * (X 27) * (X 27) * (X 10)⁻¹ * (X 5)⁻¹) 1
  c77 : R 90888 ((X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 4) * (X 3) * (X 3) * (X 34)⁻¹ * (X 29)⁻¹) 1
  c78 : R 309324 ((X 3) * (X 3) * (X 34)⁻¹ * (X 35) * (X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 12)⁻¹) 1
  c79 : R 275948 ((X 27) * (X 27) * (X 10)⁻¹ * (X 11) * (X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 36)⁻¹) 1

structure Local (R : ℕ → G → G → Prop) (X : Fin 20 → G) (j : G) : Prop extends Large R (restore X) j where
  t0 : R 104408 ((X 0)^19) 1
  t1 : R 10736 ((X 1)*(X 0)*(X 1)⁻¹*(X 0)⁻¹) 1
  t2 : R 4158 ((X 9)*(X 0)*(X 9)⁻¹*(X 0)⁻¹) 1
  t3 : R 35108 ((X 9)*(X 1)*(X 9)⁻¹*(X 1)⁻¹) 1

set_option maxHeartbeats 39000000 in
theorem derive {G : Type} [Group G] (X : Fin 20 → G) (B : Book X RushWing.fee) (j : G)
    (R : ℕ → G → G → Prop) (good : ∀ r p, B.defect false r p ↔ R r p 1)
    (odd : ∀ r p, B.defect true r p ↔ R r p j) (h : RushWing.Inputs R X j) :
    Local R X j := by
  have v0 : B.Cell (digits [34,32,34,3]) false 2052 := by
    apply (good _ _).mpr
    change R 2052 ((X 17) * ((X 16) * ((X 17) * ((X 1)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c9
  have v2 : B.Cell (digits [1,1,1,35]) false 976 := by
    apply (good _ _).mpr
    change R 976 ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 17)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c8
  have v4 : B.Cell (digits [32,32,32,0]) false 855 := by
    apply (good _ _).mpr
    change R 855 ((X 16) * ((X 16) * ((X 16) * ((X 0) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c7
  have v24 : B.Cell (digits [16,16,3]) false 423 := by
    apply (good _ _).mpr
    change R 423 ((X 8) * ((X 8) * ((X 1)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c18
  have v30 : B.Cell (digits [16,2,16,2]) false 1018 := by
    apply (good _ _).mpr
    change R 1018 ((X 8) * ((X 1) * ((X 8) * ((X 1) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c10
  have v45 : B.Cell (digits [18,32,19,33]) false 622 := by
    apply (good _ _).mpr
    change R 622 ((X 9) * ((X 16) * ((X 9)⁻¹ * ((X 16)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c3
  have v103 : B.Cell (digits [16,4,17,14]) false 647 := by
    apply (good _ _).mpr
    change R 647 ((X 8) * ((X 2) * ((X 8)⁻¹ * ((X 7) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c20
  have v108 : B.Cell (digits [16,6,17,0]) false 807 := by
    apply (good _ _).mpr
    change R 807 ((X 8) * ((X 3) * ((X 8)⁻¹ * ((X 0) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c5
  have v124 : B.Cell (digits [4,12,5,39]) false 1272 := by
    apply (good _ _).mpr
    change R 1272 ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 19)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c19
  have v125 : B.Cell (digits [14,39,12]) false 394 := by
    apply (good _ _).mpr
    change R 394 ((X 7) * ((X 19)⁻¹ * ((X 6) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c30
  have v132 : B.Cell (digits [14,39,15,38]) false 592 := by
    apply (good _ _).mpr
    change R 592 ((X 7) * ((X 19)⁻¹ * ((X 7)⁻¹ * ((X 19) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c21
  have v150 : B.Cell (digits [14,0,15,1]) false 640 := by
    apply (good _ _).mpr
    change R 640 ((X 7) * ((X 0) * ((X 7)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c17
  have v160 : B.Cell (digits [16,14,17,12]) false 448 := by
    apply (good _ _).mpr
    change R 448 ((X 8) * ((X 7) * ((X 8)⁻¹ * ((X 6) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c16
  have v201 : B.Cell (digits [20,6,21,1]) false 845 := by
    apply (good _ _).mpr
    change R 845 ((X 10) * ((X 3) * ((X 10)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c0
  have v207 : B.Cell (digits [18,6,19,7]) false 612 := by
    apply (good _ _).mpr
    change R 612 ((X 9) * ((X 3) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c13
  have v216 : B.Cell (digits [20,8,21,7]) false 612 := by
    apply (good _ _).mpr
    change R 612 ((X 10) * ((X 4) * ((X 10)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c1
  have v222 : B.Cell (digits [18,8,19,9]) false 1286 := by
    apply (good _ _).mpr
    change R 1286 ((X 9) * ((X 4) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c14
  have v240 : B.Cell (digits [2,8,3,11]) false 1971 := by
    apply (good _ _).mpr
    change R 1971 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c4
  have v302 : B.Cell (digits [4,8,5,9]) false 2110 := by
    apply (good _ _).mpr
    change R 2110 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c22
  have v303 : B.Cell (digits [5,10,4,27]) false 1824 := by
    apply (good _ _).mpr
    change R 1824 ((X 2)⁻¹ * ((X 5) * ((X 2) * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c26
  have v317 : B.Cell (digits [8,26,9,27]) false 1740 := by
    apply (good _ _).mpr
    change R 1740 ((X 4) * ((X 13) * ((X 4)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c6
  have v323 : B.Cell (digits [20,0,21,27]) false 588 := by
    apply (good _ _).mpr
    change R 588 ((X 10) * ((X 0) * ((X 10)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c2
  have v338 : B.Cell (digits [8,0,9,37]) false 834 := by
    apply (good _ _).mpr
    change R 834 ((X 4) * ((X 0) * ((X 4)⁻¹ * ((X 18)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c11
  have v339 : B.Cell (digits [0,22,37]) false 482 := by
    apply (good _ _).mpr
    change R 482 ((X 0) * ((X 11) * ((X 18)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c29
  have v341 : B.Cell (digits [0,22,1,23]) false 660 := by
    apply (good _ _).mpr
    change R 660 ((X 0) * ((X 11) * ((X 0)⁻¹ * ((X 11)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c12
  have v489 : B.Cell (digits [38,8,39,9]) false 916 := by
    apply (good _ _).mpr
    change R 916 ((X 19) * ((X 4) * ((X 19)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c23
  have v534 : B.Cell (digits [20,22,21,25]) false 845 := by
    apply (good _ _).mpr
    change R 845 ((X 10) * ((X 11) * ((X 10)⁻¹ * ((X 12)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c15
  have v552 : B.Cell (digits [22,24,23,29]) false 1154 := by
    apply (good _ _).mpr
    change R 1154 ((X 11) * ((X 12) * ((X 11)⁻¹ * ((X 14)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c24
  have v553 : B.Cell (digits [28,25,11]) false 1259 := by
    apply (good _ _).mpr
    change R 1259 ((X 14) * ((X 12)⁻¹ * ((X 5)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c25
  have v562 : B.Cell (digits [26,18,27,31]) false 1796 := by
    apply (good _ _).mpr
    change R 1796 ((X 13) * ((X 9) * ((X 13)⁻¹ * ((X 15)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c27
  have v565 : B.Cell (digits [30,19,30,19]) true 2662 := by
    apply (odd _ _).mpr
    change R 2662 ((X 15) * ((X 9)⁻¹ * ((X 15) * ((X 9)⁻¹ * (1))))) j
    simpa only [mul_assoc, mul_one] using h.c28
  have v25 : B.Cell (digits [2,17,17]) false 423 := B.inv v24 rfl
  have v26 : B.Cell (digits [16,2,17,17,17]) false 481 := charged B (digits [16]) v25 rfl (by decide +kernel)
  have v27 : B.Cell (digits [16,2,17,3]) false 904 := B.mul v26 v24 rfl
  have v28 : B.Cell (digits [16,16,2,17,3,17]) false 962 := charged B (digits [16]) v27 rfl (by decide +kernel)
  have v29 : B.Cell (digits [2,2,17,3,17]) false 1385 := B.mul v25 v28 rfl
  have v31 : B.Cell (digits [2,2,2]) false 2403 := B.mul v29 v30 rfl
  have s0 : B.Cell (digits [2,35,33,35]) false 2052 := B.inv v0 rfl
  have s1 : B.Cell (digits [18,2,35,33,35,19]) false 2110 := charged B (digits [18]) s0 rfl (by decide +kernel)
  have s2 : B.Cell (digits [34,0,0,0]) false 976 := B.inv v2 rfl
  have s3 : B.Cell (digits [18,34,0,0,0,19]) false 1034 := charged B (digits [18]) s2 rfl (by decide +kernel)
  have s4 : B.Cell (digits [18,0,32,32,32,19]) false 971 := charged B (digits [18,0]) v4 rfl (by decide +kernel)
  have s5 : B.Cell (digits [32,18,33,19]) false 622 := B.inv v45 rfl
  have s6 : B.Cell (digits [18,33,19,32]) false 690 := charged B (digits [33]) s5 rfl (by decide +kernel)
  have s7 : B.Cell (digits [18,0,32,32,19,32]) false 1661 := B.mul s4 s6 rfl
  have s8 : B.Cell (digits [33,18,33,19,32,32]) false 758 := charged B (digits [33,33]) s5 rfl (by decide +kernel)
  have s9 : B.Cell (digits [18,0,32,19,32,32]) false 2419 := B.mul s7 s8 rfl
  have s10 : B.Cell (digits [33,33,18,33,19,32,32,32]) false 826 := charged B (digits [33,33,33]) s5 rfl (by decide +kernel)
  have s11 : B.Cell (digits [18,0,19,32,32,32]) false 3245 := B.mul s9 s10 rfl
  have s12 : B.Cell (digits [1,33,33,33]) false 855 := B.inv v4 rfl
  have s13 : B.Cell (digits [33,33,33,1]) false 913 := charged B (digits [0]) s12 rfl (by decide +kernel)
  have s14 : B.Cell (digits [18,0,19,1]) false 4158 := B.mul s11 s13 rfl
  have s15 : B.Cell (digits [0,18,1,19]) false 4158 := B.inv s14 rfl
  have s16 : B.Cell (digits [18,1,19,0]) false 4216 := charged B (digits [1]) s15 rfl (by decide +kernel)
  have s17 : B.Cell (digits [18,34,0,0,19,0]) false 5250 := B.mul s3 s16 rfl
  have s18 : B.Cell (digits [1,18,1,19,0,0]) false 4274 := charged B (digits [1,1]) s15 rfl (by decide +kernel)
  have s19 : B.Cell (digits [18,34,0,19,0,0]) false 9524 := B.mul s17 s18 rfl
  have s20 : B.Cell (digits [1,1,18,1,19,0,0,0]) false 4332 := charged B (digits [1,1,1]) s15 rfl (by decide +kernel)
  have s21 : B.Cell (digits [18,34,19,0,0,0]) false 13856 := B.mul s19 s20 rfl
  have s22 : B.Cell (digits [18,34,19,35]) false 14832 := B.mul s21 v2 rfl
  have s23 : B.Cell (digits [18,2,35,33,19,35]) false 16942 := B.mul s1 s22 rfl
  have s24 : B.Cell (digits [34,18,32,19,33,35]) false 918 := charged B (digits [34]) v45 rfl (by decide +kernel)
  have s25 : B.Cell (digits [18,2,35,19,33,35]) false 17860 := B.mul s23 s24 rfl
  have s26 : B.Cell (digits [34,32,18,34,19,35,33,35]) false 15196 := charged B (digits [34,32]) s22 rfl (by decide +kernel)
  have s27 : B.Cell (digits [18,2,19,35,33,35]) false 33056 := B.mul s25 s26 rfl
  have s28 : B.Cell (digits [18,2,19,3]) false 35108 := B.mul s27 v0 rfl
  have v82 : B.Cell (digits [18,2,19,3]) false 35108 := s28
  have v93 : B.Cell (digits [18,0,19,1]) false 4158 := s14
  have v94 : B.Cell (digits [0,18,1,19]) false 4158 := B.inv v93 rfl
  have v95 : B.Cell (digits [19,0,18,1]) false 4216 := charged B (digits [19]) v94 rfl (by decide +kernel)
  have v96 : B.Cell (digits [18,21,5,2,19,0,18,1,3,4,20,19]) false 4668 := charged B (digits
        [18,21,5,2]) v95 rfl (by decide +kernel)
  have s29 : B.Cell (digits [1,1,35,1]) false 1034 := charged B (digits [0]) v2 rfl (by decide +kernel)
  have s30 : B.Cell (digits [34,0,35,1]) false 2010 := B.mul s2 s29 rfl
  have s31 : B.Cell (digits [34,32,34,0,35,1,33,35]) false 2374 := charged B (digits [34,32]) s30 rfl (by decide +kernel)
  have s32 : B.Cell (digits [2,0,35,1,33,35]) false 4426 := B.mul s0 s31 rfl
  have s33 : B.Cell (digits [32,0,32,32]) false 981 := charged B (digits [32,0]) v4 rfl (by decide +kernel)
  have s34 : B.Cell (digits [32,0,33,1]) false 1894 := B.mul s33 s13 rfl
  have s35 : B.Cell (digits [34,32,0,33,1,35]) false 2190 := charged B (digits [34]) s34 rfl (by decide +kernel)
  have s36 : B.Cell (digits [2,0,35,33,1,35]) false 6616 := B.mul s32 s35 rfl
  have s37 : B.Cell (digits [2,0,35,33,35,1]) false 8626 := B.mul s36 s30 rfl
  have s38 : B.Cell (digits [0,34,32,34,3,1]) false 2110 := charged B (digits [0]) v0 rfl (by decide +kernel)
  have s39 : B.Cell (digits [2,0,3,1]) false 10736 := B.mul s37 s38 rfl
  have v101 : B.Cell (digits [2,0,3,1]) false 10736 := s39
  have v102 : B.Cell (digits [21,5,2,0,3,1,4,20]) false 10994 := charged B (digits [21,5]) v101 rfl (by decide +kernel)
  have v104 : B.Cell (digits [17,17,2]) false 539 := charged B (digits [17,17]) v25 rfl (by decide +kernel)
  have s40 : B.Cell (digits [15,16,5,17]) false 647 := B.inv v103 rfl
  have s41 : B.Cell (digits [16,5,17,15]) false 705 := charged B (digits [14]) s40 rfl (by decide +kernel)
  have v117 : B.Cell (digits [16,5,17,15]) false 705 := s41
  have v126 : B.Cell (digits [12,14,39]) false 502 := charged B (digits [12]) v125 rfl (by decide +kernel)
  have v127 : B.Cell (digits [14,12,14,39,15]) false 560 := charged B (digits [14]) v126 rfl (by decide +kernel)
  have s42 : B.Cell (digits [13,38,15]) false 394 := B.inv v125 rfl
  have s43 : B.Cell (digits [15,13,38]) false 452 := charged B (digits [15]) s42 rfl (by decide +kernel)
  have v129 : B.Cell (digits [15,13,38]) false 452 := s43
  have v130 : B.Cell (digits [14,38,15,15,13,38,14,39,15]) false 626 := charged B (digits
        [14,38,15]) v129 rfl (by decide +kernel)
  have v131 : B.Cell (digits [14,12,15,13,38,14,39,15]) false 1186 := B.mul v127 v130 rfl
  have v133 : B.Cell (digits [39,14,38,15]) false 592 := B.inv v132 rfl
  have v134 : B.Cell (digits [14,38,15,39]) false 650 := charged B (digits [38]) v133 rfl (by decide +kernel)
  have v135 : B.Cell (digits [14,12,15,13]) false 1836 := B.mul v131 v134 rfl
  have v136 : B.Cell (digits [14,12,39]) false 2338 := B.mul v135 v126 rfl
  have v137 : B.Cell (digits [38,13,15]) false 2338 := B.inv v136 rfl
  have v138 : B.Cell (digits [4,12,5,13,15]) false 3610 := B.mul v124 v137 rfl
  have s44 : B.Cell (digits [4,17,14,16]) false 705 := charged B (digits [17]) v103 rfl (by decide +kernel)
  have s45 : B.Cell (digits [17,15,16,6,17,0,14,16]) false 923 := charged B (digits [17,15]) v108 rfl (by decide +kernel)
  have s46 : B.Cell (digits [4,6,17,0,14,16]) false 1628 := B.mul s44 s45 rfl
  have s47 : B.Cell (digits [17,15,1,14,0,16]) false 814 := charged B (digits [17,1,15]) v150 rfl (by decide +kernel)
  have s48 : B.Cell (digits [4,6,17,14,0,16]) false 2442 := B.mul s46 s47 rfl
  have s49 : B.Cell (digits [1,16,7,17]) false 807 := B.inv v108 rfl
  have s50 : B.Cell (digits [17,1,16,7]) false 865 := charged B (digits [17]) s49 rfl (by decide +kernel)
  have s51 : B.Cell (digits [4,6,17,14,16,7]) false 3307 := B.mul s48 s50 rfl
  have s52 : B.Cell (digits [6,17,15,16,5,7]) false 773 := charged B (digits [6,17]) s40 rfl (by decide +kernel)
  have s53 : B.Cell (digits [4,6,5,7]) false 4080 := B.mul s51 s52 rfl
  have v153 : B.Cell (digits [4,6,5,7]) false 4080 := s53
  have v154 : B.Cell (digits [6,4,7,5]) false 4080 := B.inv v153 rfl
  have v155 : B.Cell (digits [2,4,17,17,2,5,3]) false 875 := charged B (digits [2,4]) v104 rfl (by decide +kernel)
  have v156 : B.Cell (digits [16,16,4,17,17,2,5,3]) false 1298 := B.mul v24 v155 rfl
  have v157 : B.Cell (digits [2,4,3,16,16,5,17,17]) false 1298 := B.inv v156 rfl
  have v158 : B.Cell (digits [16,16,4,17,14,17]) false 705 := charged B (digits [16]) v103 rfl (by decide +kernel)
  have v159 : B.Cell (digits [2,4,3,16,14,17]) false 2003 := B.mul v157 v158 rfl
  have s54 : B.Cell (digits [13,16,15,17]) false 448 := B.inv v160 rfl
  have s55 : B.Cell (digits [16,15,17,13]) false 556 := charged B (digits [12]) s54 rfl (by decide +kernel)
  have v162 : B.Cell (digits [16,15,17,13]) false 556 := s55
  have v163 : B.Cell (digits [2,4,3,13]) false 2559 := B.mul v159 v162 rfl
  have s56 : B.Cell (digits [2,17,17]) false 423 := B.inv v24 rfl
  have s57 : B.Cell (digits [16,16,6,17,0,17]) false 865 := charged B (digits [16]) v108 rfl (by decide +kernel)
  have s58 : B.Cell (digits [2,6,17,0,17]) false 1288 := B.mul s56 s57 rfl
  have s59 : B.Cell (digits [16,3,16]) false 481 := charged B (digits [17]) v24 rfl (by decide +kernel)
  have s60 : B.Cell (digits [17,2,0,3,1,16]) false 10794 := charged B (digits [17]) s39 rfl (by decide +kernel)
  have s61 : B.Cell (digits [16,0,3,1,16]) false 11275 := B.mul s59 s60 rfl
  have s62 : B.Cell (digits [17,0,16,6]) false 923 := charged B (digits [17,0]) v108 rfl (by decide +kernel)
  have s63 : B.Cell (digits [16,0,3,16,6]) false 12198 := B.mul s61 s62 rfl
  have s64 : B.Cell (digits [7,17,2,17,6]) false 549 := charged B (digits [7,17]) s56 rfl (by decide +kernel)
  have s65 : B.Cell (digits [16,0,17,6]) false 12747 := B.mul s63 s64 rfl
  have s66 : B.Cell (digits [7,16,1,17]) false 12747 := B.inv s65 rfl
  have s67 : B.Cell (digits [16,1,17,7]) false 12815 := charged B (digits [6]) s66 rfl (by decide +kernel)
  have s68 : B.Cell (digits [2,6,17,17,7]) false 14103 := B.mul s58 s67 rfl
  have s69 : B.Cell (digits [6,16,16,3,7]) false 491 := charged B (digits [6]) v24 rfl (by decide +kernel)
  have s70 : B.Cell (digits [2,6,3,7]) false 14594 := B.mul s68 s69 rfl
  have v169 : B.Cell (digits [2,6,3,7]) false 14594 := s70
  have v172 : B.Cell (digits [12,2,5,3]) false 2559 := B.inv v163 rfl
  have s71 : B.Cell (digits [39,4,12,5]) false 1330 := charged B (digits [39]) v124 rfl (by decide +kernel)
  have s72 : B.Cell (digits [15,13,4,12,5]) false 1782 := B.mul s43 s71 rfl
  have s73 : B.Cell (digits [17,15,13,4,12,5,16]) false 1840 := charged B (digits [17]) s72 rfl (by decide +kernel)
  have s74 : B.Cell (digits [4,17,13,4,12,5,16]) false 2545 := B.mul s44 s73 rfl
  have s75 : B.Cell (digits [17,4,13,5,12,16,14,17,4,12,5,16]) false 1122 := charged B (digits [17,4,13,5,12]) v160 rfl (by decide +kernel)
  have s76 : B.Cell (digits [4,14,17,4,12,5,16]) false 3667 := B.mul s74 s75 rfl
  have s77 : B.Cell (digits [0,14,1,15]) false 640 := B.inv v150 rfl
  have s78 : B.Cell (digits [17,4,13,5,16,15,0,14,1,17,4,12,5,16]) false 1322 := charged B (digits [17,4,13,5,16,15]) s77 rfl (by decide +kernel)
  have s79 : B.Cell (digits [4,0,14,1,17,4,12,5,16]) false 4989 := B.mul s76 s78 rfl
  have s80 : B.Cell (digits [17,4,13,5,16,0,17,6,4,12,5,16]) false 13313 := charged B (digits [17,4,13,5]) s65 rfl (by decide +kernel)
  have s81 : B.Cell (digits [4,0,14,17,6,4,12,5,16]) false 18302 := B.mul s79 s80 rfl
  have s82 : B.Cell (digits [17,4,13,5,7,4,6,12,5,16]) false 4714 := charged B (digits [17,4,13,7,5]) s53 rfl (by decide +kernel)
  have s83 : B.Cell (digits [4,0,14,17,4,6,12,5,16]) false 23016 := B.mul s81 s82 rfl
  have s84 : B.Cell (digits [12,16,14,17]) false 556 := charged B (digits [12]) v160 rfl (by decide +kernel)
  have s85 : B.Cell (digits [16,15,17,6,16,0,14,17]) false 12979 := charged B (digits [16,15,1,17]) s65 rfl (by decide +kernel)
  have s86 : B.Cell (digits [12,6,16,0,14,17]) false 13535 := B.mul s84 s85 rfl
  have s87 : B.Cell (digits [16,15,1,14,0,17]) false 814 := charged B (digits [16,1,15]) v150 rfl (by decide +kernel)
  have s88 : B.Cell (digits [12,6,16,14,0,17]) false 14349 := B.mul s86 s87 rfl
  have s89 : B.Cell (digits [12,6,16,14,17,7]) false 27164 := B.mul s88 s67 rfl
  have s90 : B.Cell (digits [6,16,15,17,13,7]) false 624 := charged B (digits [6,12]) s54 rfl (by decide +kernel)
  have s91 : B.Cell (digits [12,6,13,7]) false 27788 := B.mul s89 s90 rfl
  have s92 : B.Cell (digits [17,4,13,7,12,6,5,16]) false 28222 := charged B (digits [17,4,7,13]) s91 rfl (by decide +kernel)
  have s93 : B.Cell (digits [4,0,14,17,4,12,6,5,16]) false 51238 := B.mul s83 s92 rfl
  have s94 : B.Cell (digits [6,4,7,5]) false 4080 := B.inv s53 rfl
  have s95 : B.Cell (digits [17,4,7,5,6,16]) false 4206 := charged B (digits [17,7]) s94 rfl (by decide +kernel)
  have s96 : B.Cell (digits [4,0,14,17,4,12,5,6,16]) false 55444 := B.mul s93 s95 rfl
  have s97 : B.Cell (digits [17,7,16,1]) false 12805 := charged B (digits [17]) s66 rfl (by decide +kernel)
  have s98 : B.Cell (digits [4,0,14,17,4,12,5,16,1]) false 68249 := B.mul s96 s97 rfl
  have s99 : B.Cell (digits [0,17,4,13,5,16,15,17,13,4,12,5,16,1]) false 1180 := charged B (digits [0,17,4,13,5,12]) s54 rfl (by decide +kernel)
  have s100 : B.Cell (digits [4,0,17,13,4,12,5,16,1]) false 69429 := B.mul s98 s99 rfl
  have s101 : B.Cell (digits [4,13,5,12,14]) false 1782 := B.inv s72 rfl
  have s102 : B.Cell (digits [0,17,4,13,5,12,14,16,1]) false 1898 := charged B (digits [0,17]) s101 rfl (by decide +kernel)
  have s103 : B.Cell (digits [4,0,17,14,16,1]) false 71327 := B.mul s100 s102 rfl
  have s104 : B.Cell (digits [0,17,15,16,5,1]) false 763 := charged B (digits [0,17]) s40 rfl (by decide +kernel)
  have s105 : B.Cell (digits [4,0,5,1]) false 72090 := B.mul s103 s104 rfl
  have v196 : B.Cell (digits [4,0,5,1]) false 72090 := s105
  have v197 : B.Cell (digits [0,4,1,5]) false 72090 := B.inv v196 rfl
  have v198 : B.Cell (digits [5,0,4,1]) false 72290 := charged B (digits [5]) v197 rfl (by decide +kernel)
  have v199 : B.Cell (digits [21,5,0,4,1,20]) false 72348 := charged B (digits [21]) v198 rfl (by decide +kernel)
  have v200 : B.Cell (digits [21,5,2,0,3,4,1,20]) false 83342 := B.mul v102 v199 rfl
  have v202 : B.Cell (digits [0,20,7,21]) false 845 := B.inv v201 rfl
  have v203 : B.Cell (digits [21,0,20,7]) false 903 := charged B (digits [21]) v202 rfl (by decide +kernel)
  have v204 : B.Cell (digits [21,5,2,0,3,4,20,7]) false 84245 := B.mul v200 v203 rfl
  have v205 : B.Cell (digits [18,21,5,2,0,3,4,20,7,19]) false 84303 := charged B (digits [18]) v204 rfl (by decide +kernel)
  have v206 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,7,19]) false 88971 := B.mul v96 v205 rfl
  have v208 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 89583 := B.mul v206 v207 rfl
  have v209 : B.Cell (digits [6,18,7,19]) false 612 := B.inv v207 rfl
  have v210 : B.Cell (digits [19,6,18,7]) false 670 := charged B (digits [19]) v209 rfl (by decide +kernel)
  have v211 : B.Cell (digits [18,21,5,2,19,6,18,7,3,4,20,19]) false 1122 := charged B (digits
        [18,21,5,2]) v210 rfl (by decide +kernel)
  have v212 : B.Cell (digits [21,5,2,6,3,7,4,20]) false 14852 := charged B (digits [21,5]) v169 rfl (by decide +kernel)
  have v213 : B.Cell (digits [5,6,4,7]) false 4280 := charged B (digits [5]) v154 rfl (by decide +kernel)
  have v214 : B.Cell (digits [21,5,6,4,7,20]) false 4338 := charged B (digits [21]) v213 rfl (by decide +kernel)
  have v215 : B.Cell (digits [21,5,2,6,3,4,7,20]) false 19190 := B.mul v212 v214 rfl
  have v217 : B.Cell (digits [6,20,9,21]) false 612 := B.inv v216 rfl
  have v218 : B.Cell (digits [21,6,20,9]) false 670 := charged B (digits [21]) v217 rfl (by decide +kernel)
  have v219 : B.Cell (digits [21,5,2,6,3,4,20,9]) false 19860 := B.mul v215 v218 rfl
  have v220 : B.Cell (digits [18,21,5,2,6,3,4,20,9,19]) false 19918 := charged B (digits [18]) v219 rfl (by decide +kernel)
  have v221 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,9,19]) false 21040 := B.mul v211 v220 rfl
  have v223 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 22326 := B.mul v221 v222 rfl
  have v224 : B.Cell (digits []) false 0 := B.refl rfl
  have v225 : B.Cell (digits [18,1,19,0]) false 4216 := s16
  have v226 : B.Cell (digits [2,18,1,19,0,3]) false 4352 := charged B (digits [2]) v225 rfl (by decide +kernel)
  have v227 : B.Cell (digits [18,2,1,19,0,3]) false 39460 := B.mul v82 v226 rfl
  have v228 : B.Cell (digits [2,1,18,1,19,0,0,3]) false 4410 := charged B (digits [2,1]) v225 rfl (by decide +kernel)
  have v229 : B.Cell (digits [18,2,1,1,19,0,0,3]) false 43870 := B.mul v227 v228 rfl
  have v230 : B.Cell (digits [2,1,1,18,1,19,0,0,0,3]) false 4468 := charged B (digits [2,1,1])
        v225 rfl (by decide +kernel)
  have v231 : B.Cell (digits [18,2,1,1,1,19,0,0,0,3]) false 48338 := B.mul v229 v230 rfl
  have v232 : B.Cell (digits [2,1,1,1,18,1,19,0,0,0,0,3]) false 4526 := charged B (digits
        [2,1,1,1]) v225 rfl (by decide +kernel)
  have v233 : B.Cell (digits [18,2,1,1,1,1,19,0,0,0,0,3]) false 52864 := B.mul v231 v232 rfl
  have v234 : B.Cell (digits [2,1,1,1,1,18,1,19,0,0,0,0,0,3]) false 4584 := charged B (digits
        [2,1,1,1,1]) v225 rfl (by decide +kernel)
  have v235 : B.Cell (digits [18,2,1,1,1,1,1,19,0,0,0,0,0,3]) false 57448 := B.mul v233 v234 rfl
  have v236 : B.Cell (digits [2,1,1,1,1,1,18,1,19,0,0,0,0,0,0,3]) false 4642 := charged B (digits
        [2,1,1,1,1,1]) v225 rfl (by decide +kernel)
  have v237 : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 62090 := B.mul v235
        v236 rfl
  have v238 : B.Cell (digits [2,1,1,1,1,1,1,18,0,0,0,0,0,0,3,19]) false 62090 := B.inv v237 rfl
  have v239 : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 62148 := charged B (digits
        [19]) v238 rfl (by decide +kernel)
  have s106 : B.Cell (digits [0,2,1,3]) false 10736 := B.inv s39 rfl
  have s107 : B.Cell (digits [2,1,3,0]) false 10794 := charged B (digits [1]) s106 rfl (by decide +kernel)
  have v242 : B.Cell (digits [2,1,3,0]) false 10794 := s107
  have v243 : B.Cell (digits [1,2,1,3,0,0]) false 10852 := charged B (digits [1]) v242 rfl (by decide +kernel)
  have v244 : B.Cell (digits [2,1,1,3,0,0]) false 21646 := B.mul v242 v243 rfl
  have v245 : B.Cell (digits [1,1,2,1,3,0,0,0]) false 10910 := charged B (digits [1,1]) v242 rfl (by decide +kernel)
  have v246 : B.Cell (digits [2,1,1,1,3,0,0,0]) false 32556 := B.mul v244 v245 rfl
  have v247 : B.Cell (digits [1,1,1,2,1,3,0,0,0,0]) false 10968 := charged B (digits [1,1,1]) v242 rfl (by decide +kernel)
  have v248 : B.Cell (digits [2,1,1,1,1,3,0,0,0,0]) false 43524 := B.mul v246 v247 rfl
  have v249 : B.Cell (digits [1,1,1,1,2,1,3,0,0,0,0,0]) false 11026 := charged B (digits [1,1,1,1])
        v242 rfl (by decide +kernel)
  have v250 : B.Cell (digits [2,1,1,1,1,1,3,0,0,0,0,0]) false 54550 := B.mul v248 v249 rfl
  have v251 : B.Cell (digits [1,1,1,1,1,2,1,3,0,0,0,0,0,0]) false 11084 := charged B (digits
        [1,1,1,1,1]) v242 rfl (by decide +kernel)
  have v252 : B.Cell (digits [2,1,1,1,1,1,1,3,0,0,0,0,0,0]) false 65634 := B.mul v250 v251 rfl
  have v253 : B.Cell (digits [1,1,1,1,1,1,2,0,0,0,0,0,0,3]) false 65634 := B.inv v252 rfl
  have v254 : B.Cell (digits [2,1,1,1,1,1,1,2,0,0,0,0,0,0,3,3]) false 65770 := charged B (digits
        [2]) v253 rfl (by decide +kernel)
  have v255 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,3,0,0,0,0,0,0]) false 65982
        := charged B (digits [1,1,1,1,1,1]) v253 rfl (by decide +kernel)
  have v256 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3]) false 131616
        := B.mul v255 v253 rfl
  have v257 : B.Cell (digits [2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 131888 := charged B (digits [2,2]) v256 rfl (by decide +kernel)
  have v258 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 197658 := B.mul v254 v257 rfl
  have s108 : B.Cell (digits [34,1,1,1,35,35]) false 1272 := charged B (digits [34]) v2 rfl (by decide +kernel)
  have s109 : B.Cell (digits [1,1,1,1,1,1,35,35]) false 2248 := B.mul v2 s108 rfl
  have s110 : B.Cell (digits [34,34,1,1,1,35,35,35]) false 1568 := charged B (digits [34,34]) v2 rfl (by decide +kernel)
  have s111 : B.Cell (digits [1,1,1,1,1,1,1,1,1,35,35,35]) false 3816 := B.mul s109 s110 rfl
  have s112 : B.Cell (digits [34,34,34,1,1,1,35,35,35,35]) false 1864 := charged B (digits [34,34,34]) v2 rfl (by decide +kernel)
  have s113 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,35,35,35,35]) false 5680 := B.mul s111 s112 rfl
  have s114 : B.Cell (digits [34,34,34,34,1,1,1,35,35,35,35,35]) false 2160 := charged B (digits [34,34,34,34]) v2 rfl (by decide +kernel)
  have s115 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,35,35,35,35,35]) false 7840 := B.mul s113 s114 rfl
  have s116 : B.Cell (digits [34,34,34,34,34,1,1,1,35,35,35,35,35,35]) false 2456 := charged B (digits [34,34,34,34,34]) v2 rfl (by decide +kernel)
  have s117 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,35,35,35,35,35,35]) false 10296 := B.mul s115 s116 rfl
  have s118 : B.Cell (digits [34,34,34,34,34,34,1,33,33,33,35,35,35,35,35,35]) false 2631 := charged B (digits [34,34,34,34,34,34]) s12 rfl (by decide +kernel)
  have s119 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,33,33,33,35,35,35,35,35,35]) false 12927 := B.mul s117 s118 rfl
  have s120 : B.Cell (digits [32,34,0,0,0,33]) false 1044 := charged B (digits [32]) s2 rfl (by decide +kernel)
  have s121 : B.Cell (digits [0,32,1,33]) false 1894 := B.inv s34 rfl
  have s122 : B.Cell (digits [32,1,33,0]) false 1952 := charged B (digits [1]) s121 rfl (by decide +kernel)
  have s123 : B.Cell (digits [32,34,0,0,33,0]) false 2996 := B.mul s120 s122 rfl
  have s124 : B.Cell (digits [1,32,1,33,0,0]) false 2010 := charged B (digits [1,1]) s121 rfl (by decide +kernel)
  have s125 : B.Cell (digits [32,34,0,33,0,0]) false 5006 := B.mul s123 s124 rfl
  have s126 : B.Cell (digits [1,1,32,1,33,0,0,0]) false 2068 := charged B (digits [1,1,1]) s121 rfl (by decide +kernel)
  have s127 : B.Cell (digits [32,34,33,0,0,0]) false 7074 := B.mul s125 s126 rfl
  have s128 : B.Cell (digits [32,34,33,35]) false 8050 := B.mul s127 v2 rfl
  have s129 : B.Cell (digits [34,32,35,33]) false 8050 := B.inv s128 rfl
  have s130 : B.Cell (digits [34,34,34,34,34,34,32,35,33,35,35,35,35,35]) false 9530 := charged B (digits [34,34,34,34,34]) s129 rfl (by decide +kernel)
  have s131 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,33,33,35,33,35,35,35,35,35]) false 22457 := B.mul s119 s130 rfl
  have s132 : B.Cell (digits [34,34,34,34,34,32,35,33,35,35,35,35]) false 9234 := charged B (digits [34,34,34,34]) s129 rfl (by decide +kernel)
  have s133 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,33,33,35,35,33,35,35,35,35]) false 31691 := B.mul s131 s132 rfl
  have s134 : B.Cell (digits [34,34,34,34,32,35,33,35,35,35]) false 8938 := charged B (digits [34,34,34]) s129 rfl (by decide +kernel)
  have s135 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,33,33,35,35,35,33,35,35,35]) false 40629 := B.mul s133 s134 rfl
  have s136 : B.Cell (digits [34,34,34,32,35,33,35,35]) false 8642 := charged B (digits [34,34]) s129 rfl (by decide +kernel)
  have s137 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,33,33,35,35,35,35,33,35,35]) false 49271 := B.mul s135 s136 rfl
  have s138 : B.Cell (digits [34,34,32,35,33,35]) false 8346 := charged B (digits [34]) s129 rfl (by decide +kernel)
  have s139 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,33,33,35,35,35,35,35,33,35]) false 57617 := B.mul s137 s138 rfl
  have s140 : B.Cell (digits [34,32,34,34,34,34,34,32,35,33,35,35,35,35,33,35]) false 9598 := charged B (digits [34,32,34,34,34,34]) s129 rfl (by decide +kernel)
  have s141 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,33,35,33,35,35,35,35,33,35]) false 67215 := B.mul s139 s140 rfl
  have s142 : B.Cell (digits [34,32,34,34,34,34,32,35,33,35,35,35,33,35]) false 9302 := charged B (digits [34,32,34,34,34]) s129 rfl (by decide +kernel)
  have s143 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,33,35,35,33,35,35,35,33,35]) false 76517 := B.mul s141 s142 rfl
  have s144 : B.Cell (digits [34,32,34,34,34,32,35,33,35,35,33,35]) false 9006 := charged B (digits [34,32,34,34]) s129 rfl (by decide +kernel)
  have s145 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,33,35,35,35,33,35,35,33,35]) false 85523 := B.mul s143 s144 rfl
  have s146 : B.Cell (digits [34,32,34,34,32,34,34,34,32,35,33,35,35,33,35,35,33,35]) false 9666 := charged B (digits [34,32,34,34,32,34,34]) s129 rfl (by decide +kernel)
  have s147 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,35,33,35,35,33,35,35,33,35]) false 95189 := B.mul s145 s146 rfl
  have s148 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,35,33,35,35,33,35,3]) false 97241 := B.mul s147 v0 rfl
  have s149 : B.Cell (digits [2,34,32,34,3,3]) false 2188 := charged B (digits [2]) v0 rfl (by decide +kernel)
  have s150 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,35,33,35,3,3]) false 99429 := B.mul s148 s149 rfl
  have s151 : B.Cell (digits [2,2,34,32,34,3,3,3]) false 2324 := charged B (digits [2,2]) v0 rfl (by decide +kernel)
  have s152 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3]) false 101753 := B.mul s150 s151 rfl
  have s153 : B.Cell (digits [16,16,2,2,17,17,3,17,17]) false 675 := charged B (digits [16,16,2]) s56 rfl (by decide +kernel)
  have s154 : B.Cell (digits [2,2,2,17,17,3,17,17]) false 1098 := B.mul s56 s153 rfl
  have s155 : B.Cell (digits [16,16,2,16,2,17]) false 1076 := charged B (digits [16]) v30 rfl (by decide +kernel)
  have s156 : B.Cell (digits [2,2,2,17,2,17]) false 2174 := B.mul s154 s155 rfl
  have s157 : B.Cell (digits [2,2,2]) false 2655 := B.mul s156 s59 rfl
  have s158 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 104408 := B.mul s152 s157 rfl
  have s159 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) false 104408 := B.inv s158 rfl
  have v297 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) false 104408 := s159
  have v298 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 104408 := B.inv
        v297 rfl
  have v299 : B.Cell (digits [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 106811 :=
        B.mul v31 v298 rfl
  have v300 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 304469 :=
        B.mul v258 v299 rfl
  have v301 : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 65982 := charged B (digits
        [0,0,0,0,0,0]) v252 rfl (by decide +kernel)
  have v304 : B.Cell (digits [26,5,11,4]) false 1824 := B.inv v303 rfl
  have v305 : B.Cell (digits [4,26,5,11]) false 2024 := charged B (digits [4]) v304 rfl (by decide +kernel)
  have v306 : B.Cell (digits [8,4,26,5,11,9]) false 2150 := charged B (digits [8]) v305 rfl (by decide +kernel)
  have v307 : B.Cell (digits [4,8,26,5,11,9]) false 4260 := B.mul v302 v306 rfl
  have v308 : B.Cell (digits [8,4,9,5]) false 2110 := B.inv v302 rfl
  have s160 : B.Cell (digits [8,4,9,5]) false 2110 := B.inv v302 rfl
  have s161 : B.Cell (digits [4,9,5,8]) false 2236 := charged B (digits [9]) s160 rfl (by decide +kernel)
  have v309 : B.Cell (digits [4,9,5,8]) false 2236 := s161
  have v310 : B.Cell (digits [8,10,4,9,5,8,11,9]) false 2870 := charged B (digits [8,10]) v309 rfl (by decide +kernel)
  have v311 : B.Cell (digits [4,8,26,9,5,8,11,9]) false 7130 := B.mul v307 v310 rfl
  have s162 : B.Cell (digits [4,27,5,10]) false 2234 := charged B (digits [4,27]) v303 rfl (by decide +kernel)
  have v313 : B.Cell (digits [4,27,5,10]) false 2234 := s162
  have v314 : B.Cell (digits [8,10,9,4,27,5,10,8,11,9]) false 2994 := charged B (digits [8,10,9])
        v313 rfl (by decide +kernel)
  have v315 : B.Cell (digits [4,8,26,9,27,5,10,8,11,9]) false 10124 := B.mul v311 v314 rfl
  have v316 : B.Cell (digits [8,10,9,11,4,26,8,27,9,5]) false 10124 := B.inv v315 rfl
  have v318 : B.Cell (digits [4,8,26,9,27,5]) false 1940 := charged B (digits [4]) v317 rfl (by decide +kernel)
  have v319 : B.Cell (digits [8,10,9,11]) false 12064 := B.mul v316 v318 rfl
  have v320 : B.Cell (digits [21,5,2,8,3,11,4,20]) false 2229 := charged B (digits [21,5]) v240 rfl (by decide +kernel)
  have v321 : B.Cell (digits [21,5,10,4,27,20]) false 1882 := charged B (digits [21]) v303 rfl (by decide +kernel)
  have v322 : B.Cell (digits [21,5,2,8,3,4,27,20]) false 4111 := B.mul v320 v321 rfl
  have v324 : B.Cell (digits [26,20,1,21]) false 588 := B.inv v323 rfl
  have v325 : B.Cell (digits [21,26,20,1]) false 646 := charged B (digits [21]) v324 rfl (by decide +kernel)
  have v326 : B.Cell (digits [21,5,2,8,3,4,20,1]) false 4757 := B.mul v322 v325 rfl
  have v327 : B.Cell (digits [0,21,5,2,0,3,4,20,7,1]) false 84303 := charged B (digits [0]) v204 rfl (by decide +kernel)
  have v328 : B.Cell (digits [21,5,2,8,0,3,4,20,7,1]) false 89060 := B.mul v326 v327 rfl
  have v329 : B.Cell (digits [0,21,5,2,9,3,4,20]) false 4757 := B.inv v326 rfl
  have s163 : B.Cell (digits [21,5,2,8,3,11,4,20]) false 2229 := charged B (digits [21,5]) v240 rfl (by decide +kernel)
  have s164 : B.Cell (digits [21,5,10,4,27,20]) false 1882 := charged B (digits [21]) v303 rfl (by decide +kernel)
  have s165 : B.Cell (digits [21,5,2,8,3,4,27,20]) false 4111 := B.mul s163 s164 rfl
  have s166 : B.Cell (digits [26,20,1,21]) false 588 := B.inv v323 rfl
  have s167 : B.Cell (digits [21,26,20,1]) false 646 := charged B (digits [21]) s166 rfl (by decide +kernel)
  have s168 : B.Cell (digits [21,5,2,8,3,4,20,1]) false 4757 := B.mul s165 s167 rfl
  have s169 : B.Cell (digits [0,21,5,2,9,3,4,20]) false 4757 := B.inv s168 rfl
  have s170 : B.Cell (digits [21,5,2,9,3,4,20,0]) false 4815 := charged B (digits [1]) s169 rfl (by decide +kernel)
  have v330 : B.Cell (digits [21,5,2,9,3,4,20,0]) false 4815 := s170
  have v331 : B.Cell (digits [0,6,21,5,2,9,3,4,20,0,7,1]) false 4941 := charged B (digits [0,6])
        v330 rfl (by decide +kernel)
  have v332 : B.Cell (digits [21,5,2,8,0,9,3,4,20,0,7,1]) false 94001 := B.mul v328 v331 rfl
  have s171 : B.Cell (digits [21,5,2,0,3,1,4,20]) false 10994 := charged B (digits [21,5]) s39 rfl (by decide +kernel)
  have s172 : B.Cell (digits [0,4,1,5]) false 72090 := B.inv s105 rfl
  have s173 : B.Cell (digits [21,5,0,4,1,20]) false 72348 := charged B (digits [21,5]) s172 rfl (by decide +kernel)
  have s174 : B.Cell (digits [21,5,2,0,3,4,1,20]) false 83342 := B.mul s171 s173 rfl
  have s175 : B.Cell (digits [0,20,7,21]) false 845 := B.inv v201 rfl
  have s176 : B.Cell (digits [21,0,20,7]) false 903 := charged B (digits [21]) s175 rfl (by decide +kernel)
  have s177 : B.Cell (digits [21,5,2,0,3,4,20,7]) false 84245 := B.mul s174 s176 rfl
  have s178 : B.Cell (digits [6,21,5,2,1,3,4,20]) false 84245 := B.inv s177 rfl
  have s179 : B.Cell (digits [21,5,2,1,3,4,20,6]) false 84313 := charged B (digits [7]) s178 rfl (by decide +kernel)
  have v334 : B.Cell (digits [21,5,2,1,3,4,20,6]) false 84313 := s179
  have v335 : B.Cell (digits [0,6,1,21,5,2,1,3,4,20,6,0,7,1]) false 84497 := charged B (digits
        [0,6,1]) v334 rfl (by decide +kernel)
  have v336 : B.Cell (digits [21,5,2,8,0,9,1,3,4,20,6,0,7,1]) false 178498 := B.mul v332 v335 rfl
  have v337 : B.Cell (digits [0,6,1,7,21,5,2,0,8,1,9,3,4,20]) false 178498 := B.inv v336 rfl
  have v340 : B.Cell (digits [36,23,1]) false 482 := B.inv v339 rfl
  have v342 : B.Cell (digits [36,1,23]) false 1142 := B.mul v340 v341 rfl
  have v343 : B.Cell (digits [8,0,9,1,23]) false 1976 := B.mul v338 v342 rfl
  have v355 : B.Cell (digits [22,0,8,1,9]) false 1976 := B.inv v343 rfl
  have s180 : B.Cell (digits [3,4,20,0,21,5,2,9]) false 5151 := charged B (digits [3,4,20]) s169 rfl (by decide +kernel)
  have v365 : B.Cell (digits [3,4,20,0,21,5,2,9]) false 5151 := s180
  have v370 : B.Cell (digits [3,4,20,6,21,1,5,2]) false 1181 := charged B (digits [3,4]) v201 rfl (by decide +kernel)
  have v371 : B.Cell (digits [3,4,0,5,1,2]) false 72226 := charged B (digits [3]) v196 rfl (by decide +kernel)
  have v372 : B.Cell (digits [3,4,20,6,21,5,1,2]) false 73407 := B.mul v370 v371 rfl
  have v373 : B.Cell (digits [0,3,1,2]) false 10872 := charged B (digits [3]) v101 rfl (by decide +kernel)
  have v374 : B.Cell (digits [3,0,2,1]) false 10872 := B.inv v373 rfl
  have v375 : B.Cell (digits [3,4,20,6,21,5,2,1]) false 84279 := B.mul v372 v374 rfl
  have s181 : B.Cell (digits [7,1,6,1,7,0,6,0,16,6,17,7,1,6,0,7,0,6]) false 1311 := charged B (digits [7,1,6,1,7,0,6,0]) v108 rfl (by decide +kernel)
  have s182 : B.Cell (digits [7,1,6,1,7,0,6,16,0,17,1,6,0,7,0,6]) false 13193 := charged B (digits [7,1,6,1,7,0,6]) s65 rfl (by decide +kernel)
  have s183 : B.Cell (digits [7,1,6,1,7,0,6,0,16,6,0,17,1,6,0,7,0,6]) false 14504 := B.mul s181 s182 rfl
  have s184 : B.Cell (digits [7,1,6,1,7,0,16,6,17,6,0,7,0,6]) false 1185 := charged B (digits [7,1,6,1,7,0]) v108 rfl (by decide +kernel)
  have s185 : B.Cell (digits [7,1,6,1,7,0,6,0,16,6,0,6,17,6,0,7,0,6]) false 15689 := B.mul s183 s184 rfl
  have s186 : B.Cell (digits [7,1,6,1,7,16,1,17,0,7,0,6]) false 12999 := charged B (digits [7,1,6,1]) s66 rfl (by decide +kernel)
  have s187 : B.Cell (digits [7,1,6,1,7,0,6,0,16,6,0,6,1,17,0,7,0,6]) false 28688 := B.mul s185 s186 rfl
  have s188 : B.Cell (digits [7,1,6,1,16,7,17,7,0,6]) false 1001 := charged B (digits [7,1,6]) s49 rfl (by decide +kernel)
  have s189 : B.Cell (digits [7,1,6,1,7,0,6,0,16,6,0,6,1,7,17,7,0,6]) false 29689 := B.mul s187 s188 rfl
  have s190 : B.Cell (digits [7,1,6,16,0,17,0,6]) false 12941 := charged B (digits [7,1,6]) s65 rfl (by decide +kernel)
  have s191 : B.Cell (digits [7,1,6,1,7,0,6,0,16,6,0,6,1,7,0,17,0,6]) false 42630 := B.mul s189 s190 rfl
  have s192 : B.Cell (digits [7,1,16,7,17,6]) false 875 := charged B (digits [7]) s49 rfl (by decide +kernel)
  have s193 : B.Cell (digits [7,1,6,1,7,0,6,0,16,6,0,6,1,7,0,7,17,6]) false 43505 := B.mul s191 s192 rfl
  have s194 : B.Cell (digits [7,1,6,1,7,0,6,0,16,6,0,6,1,7,0,7,1,17]) false 56252 := B.mul s193 s66 rfl
  have s195 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,3,4,20,0,6,1,7,0,7,1]) false 84749 := charged B (digits [0,6,1,6,0,7,1,7]) s177 rfl (by decide +kernel)
  have s196 : B.Cell (digits [0,6,1,6,0,7,1,21,5,2,8,3,4,20,6,1,7,0,7,1]) false 5193 := charged B (digits [0,6,1,6,0,7,1]) s168 rfl (by decide +kernel)
  have s197 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,8,3,4,20,6,1,7,0,7,1]) false 89942 := B.mul s195 s196 rfl
  have s198 : B.Cell (digits [0,6,1,6,0,7,21,5,2,0,3,4,20,1,7,0,7,1]) false 84623 := charged B (digits [0,6,1,6,0,7]) s177 rfl (by decide +kernel)
  have s199 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,8,0,3,4,20,1,7,0,7,1]) false 174565 := B.mul s197 s198 rfl
  have s200 : B.Cell (digits [0,6,1,6,0,21,5,2,9,3,4,20,7,0,7,1]) false 5009 := charged B (digits [0,6,1,6]) s169 rfl (by decide +kernel)
  have s201 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,8,0,9,3,4,20,7,0,7,1]) false 179574 := B.mul s199 s200 rfl
  have s202 : B.Cell (digits [0,6,1,6,21,5,2,1,3,4,20,0,7,1]) false 84429 := charged B (digits [0,6,1]) s178 rfl (by decide +kernel)
  have s203 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,8,0,9,1,3,4,20,0,7,1]) false 264003 := B.mul s201 s202 rfl
  have s204 : B.Cell (digits [0,6,1,21,5,2,8,3,4,20,7,1]) false 4941 := charged B (digits [0,6,1]) s168 rfl (by decide +kernel)
  have s205 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,8,0,9,1,8,3,4,20,7,1]) false 268944 := B.mul s203 s204 rfl
  have s206 : B.Cell (digits [0,6,21,5,2,1,3,4,20,1]) false 84303 := charged B (digits [0]) s178 rfl (by decide +kernel)
  have s207 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,8,0,9,1,8,1,3,4,20,1]) false 353247 := B.mul s205 s206 rfl
  have s208 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,8,0,9,1,8,1,9,3,4,20]) false 358004 := B.mul s207 s169 rfl
  have s209 : B.Cell (digits [36,23,1]) false 482 := B.inv v339 rfl
  have s210 : B.Cell (digits [8,0,9,23,1]) false 1316 := B.mul v338 s209 rfl
  have s211 : B.Cell (digits [0,22,8,1,9]) false 1316 := B.inv s210 rfl
  have s212 : B.Cell (digits [0,22,0,8,1,9,0,22,1,23,1]) false 1626 := charged B (digits [0,22,0,23,1]) s211 rfl (by decide +kernel)
  have s213 : B.Cell (digits [8,0,9,0,8,1,9,0,22,1,23,1]) false 2942 := B.mul s210 s212 rfl
  have s214 : B.Cell (digits [22,0,23,1]) false 660 := B.inv v341 rfl
  have s215 : B.Cell (digits [0,22,0,23,1,1]) false 718 := charged B (digits [0]) s214 rfl (by decide +kernel)
  have s216 : B.Cell (digits [8,0,9,0,8,1,9,1]) false 3660 := B.mul s213 s215 rfl
  have s217 : B.Cell (digits [21,5,2,8,0,9,0,8,1,9,1,3,4,20]) false 4054 := charged B (digits [21,5,2]) s216 rfl (by decide +kernel)
  have s218 : B.Cell (digits [0,6,1,6,0,7,1,7]) false 362058 := B.mul s208 s217 rfl
  have s219 : B.Cell (digits [16,0,6,1,6,0,7,1,7,17]) false 362116 := charged B (digits [16]) s218 rfl (by decide +kernel)
  have s220 : B.Cell (digits [7,1,6,1,7,0,6,0]) false 418368 := B.mul s194 s219 rfl
  have s221 : B.Cell (digits [1,7,1,6,0,7,0,6]) false 418368 := B.inv s220 rfl
  have s222 : B.Cell (digits [6,0,7,0,6,1,7,1]) false 418552 := charged B (digits [0,6,0]) s221 rfl (by decide +kernel)
  have v415 : B.Cell (digits [6,0,7,0,6,1,7,1]) false 418552 := s222
  have v424 : B.Cell (digits [0,6,1,6,0,7,1,7]) false 362058 := s218
  have v425 : B.Cell (digits [15,16,14,17,12,14]) false 506 := charged B (digits [15]) v160 rfl (by decide +kernel)
  have v426 : B.Cell (digits [16,4,14,17,12,14]) false 1153 := B.mul v103 v425 rfl
  have v427 : B.Cell (digits [15,13,16,5,17,15,12,14]) false 871 := charged B (digits [15,13]) v117 rfl (by decide +kernel)
  have v428 : B.Cell (digits [16,4,14,5,17,15,12,14]) false 2024 := B.mul v426 v427 rfl
  have v429 : B.Cell (digits [15,13,14,16,15,17,13,15,12,14]) false 780 := charged B (digits
        [15,13,14]) v162 rfl (by decide +kernel)
  have v430 : B.Cell (digits [16,4,14,5,15,17,13,15,12,14]) false 2804 := B.mul v428 v429 rfl
  have v431 : B.Cell (digits [15,13,14,12]) false 2002 := charged B (digits [15,13]) v135 rfl (by decide +kernel)
  have v432 : B.Cell (digits [16,4,14,5,15,17]) false 4806 := B.mul v430 v431 rfl
  have v433 : B.Cell (digits [4,14,5,15]) false 4864 := charged B (digits [17]) v432 rfl (by decide +kernel)
  have v434 : B.Cell (digits [15,4,14,5]) false 4922 := charged B (digits [15]) v433 rfl (by decide +kernel)
  have v435 : B.Cell (digits [16,12,2,5,3,17]) false 2617 := charged B (digits [16]) v172 rfl (by decide +kernel)
  have v436 : B.Cell (digits [2,16,3,17]) false 904 := B.inv v27 rfl
  have v437 : B.Cell (digits [3,17,2,16]) false 1098 := charged B (digits [3,17]) v436 rfl (by decide +kernel)
  have v438 : B.Cell (digits [2,16,4,3,17,2,16,5,17,3]) false 1492 := charged B (digits [2,16,4])
        v437 rfl (by decide +kernel)
  have v439 : B.Cell (digits [16,2,4,3,17,2,16,5,17,3]) false 2396 := B.mul v27 v438 rfl
  have v440 : B.Cell (digits [16,12,17,2,16,5,17,3]) false 5013 := B.mul v435 v439 rfl
  have v441 : B.Cell (digits [2,16,4,17,14,3]) false 783 := charged B (digits [2]) v103 rfl (by decide +kernel)
  have v442 : B.Cell (digits [16,12,17,2,14,3]) false 5796 := B.mul v440 v441 rfl
  have v443 : B.Cell (digits [15,16,12,17,2,14,3,14]) false 5854 := charged B (digits [15]) v442 rfl (by decide +kernel)
  have v444 : B.Cell (digits [16,4,12,17,2,14,3,14]) false 6501 := B.mul v103 v443 rfl
  have v445 : B.Cell (digits [15,2,15,3,16,5,17,15,2,14,3,14]) false 1093 := charged B (digits
        [15,2,15,3]) v117 rfl (by decide +kernel)
  have v446 : B.Cell (digits [16,4,12,5,17,15,2,14,3,14]) false 7594 := B.mul v444 v445 rfl
  have v447 : B.Cell (digits [2,15,3,16,13,17]) false 5796 := B.inv v442 rfl
  have v448 : B.Cell (digits [16,13,17,2,15,3]) false 6020 := charged B (digits [16,13,17]) v447 rfl (by decide +kernel)
  have v449 : B.Cell (digits [15,2,15,3,14,16,13,17,2,15,3,15,2,14,3,14]) false 6466 := charged B
        (digits [15,2,15,3,14]) v448 rfl (by decide +kernel)
  have v450 : B.Cell (digits [16,4,12,5,13,17,2,15,3,15,2,14,3,14]) false 14060 := B.mul v446
        v449 rfl
  have v451 : B.Cell (digits [15,2,15,3,14,2,14,3,16,12,4,13,5,17]) false 14060 := B.inv v450 rfl
  have v452 : B.Cell (digits [16,4,12,5,13,15,17]) false 3668 := charged B (digits [16]) v138 rfl (by decide +kernel)
  have v453 : B.Cell (digits [15,2,15,3,14,2,14,3,16,15,17]) false 17728 := B.mul v451 v452 rfl
  have v454 : B.Cell (digits [15,2,15,3,14,2,14,3,12]) false 18176 := B.mul v453 v160 rfl
  have v455 : B.Cell (digits [2,15,3,14,2,14,3,12,15]) false 18234 := charged B (digits [14]) v454 rfl (by decide +kernel)
  have v456 : B.Cell (digits [14,2,14,3,12,15,2,15,3]) false 18564 := charged B (digits [2,14,3])
        v455 rfl (by decide +kernel)
  have v457 : B.Cell (digits [13,16,12,17,2,14,3,12]) false 5904 := charged B (digits [13]) v442 rfl (by decide +kernel)
  have v458 : B.Cell (digits [16,14,12,17,2,14,3,12]) false 6352 := B.mul v160 v457 rfl
  have v459 : B.Cell (digits [13,2,15,3,16,15,17,13,2,14,3,12]) false 994 := charged B (digits
        [13,2,15,3]) v162 rfl (by decide +kernel)
  have v460 : B.Cell (digits [16,14,12,15,17,13,2,14,3,12]) false 7346 := B.mul v458 v459 rfl
  have v461 : B.Cell (digits [13,2,15,3,12,16,13,17,2,15,3,13,2,14,3,12]) false 6566 := charged B
        (digits [13,2,15,3,12]) v448 rfl (by decide +kernel)
  have v462 : B.Cell (digits [16,14,12,15,13,17,2,15,3,13,2,14,3,12]) false 13912 := B.mul v460
        v461 rfl
  have v463 : B.Cell (digits [13,2,15,3,12,2,14,3,16,12,14,13,15,17]) false 13912 := B.inv v462 rfl
  have v464 : B.Cell (digits [16,14,12,15,13,17]) false 1894 := charged B (digits [16]) v135 rfl (by decide +kernel)
  have v465 : B.Cell (digits [13,2,15,3,12,2,14,3]) false 15806 := B.mul v463 v464 rfl
  have v466 : B.Cell (digits [2,15,3,13,2,14,3,12]) false 15806 := B.inv v465 rfl
  have v467 : B.Cell (digits [2,14,3,12,2,15,3,13]) false 16244 := charged B (digits [2,14,3,12])
        v466 rfl (by decide +kernel)
  have v468 : B.Cell (digits [12,2,14,3,13,2,15,3]) false 16244 := B.inv v467 rfl
  have v469 : B.Cell (digits [2,14,3,13,2,15,3,12]) false 17012 := charged B (digits
        [2,14,3,13,2,15,3]) v468 rfl (by decide +kernel)
  have v470 : B.Cell (digits [2,14,3,14,13,2,15,3,12,2,14,3,15,2,15,3]) false 17730 := charged B
        (digits [2,14,3,14,2,15,3]) v469 rfl (by decide +kernel)
  have v471 : B.Cell (digits [14,12,2,14,3,15,2,15,3]) false 36294 := B.mul v456 v470 rfl
  have v472 : B.Cell (digits [2,14,3,14,2,15,3,13,15]) false 36294 := B.inv v471 rfl
  have v473 : B.Cell (digits [2,14,3,14,2,15,3,39]) false 38632 := B.mul v472 v136 rfl
  have v474 : B.Cell (digits [12,14,13,15]) false 1836 := B.inv v135 rfl
  have v475 : B.Cell (digits [5,8,4,9]) false 2310 := charged B (digits [5]) v308 rfl (by decide +kernel)
  have v476 : B.Cell (digits [38,4,13,5]) false 1272 := B.inv v124 rfl
  have v477 : B.Cell (digits [5,38,4,13]) false 1472 := charged B (digits [5]) v476 rfl (by decide +kernel)
  have v478 : B.Cell (digits [8,5,38,4,13,9]) false 1598 := charged B (digits [8]) v477 rfl (by decide +kernel)
  have v479 : B.Cell (digits [5,8,38,4,13,9]) false 3908 := B.mul v475 v478 rfl
  have s223 : B.Cell (digits [5,9,4,8]) false 2436 := charged B (digits [9,5]) v302 rfl (by decide +kernel)
  have v481 : B.Cell (digits [5,9,4,8]) false 2436 := s223
  have v482 : B.Cell (digits [8,12,5,9,4,8,13,9]) false 2670 := charged B (digits [8,12]) v481 rfl (by decide +kernel)
  have v483 : B.Cell (digits [5,8,38,9,4,8,13,9]) false 6578 := B.mul v479 v482 rfl
  have s224 : B.Cell (digits [5,39,4,12]) false 1530 := charged B (digits [5,39]) v124 rfl (by decide +kernel)
  have v485 : B.Cell (digits [5,39,4,12]) false 1530 := s224
  have v486 : B.Cell (digits [8,12,9,5,39,4,12,8,13,9]) false 1890 := charged B (digits [8,12,9])
        v485 rfl (by decide +kernel)
  have v487 : B.Cell (digits [5,8,38,9,39,4,12,8,13,9]) false 8468 := B.mul v483 v486 rfl
  have v488 : B.Cell (digits [8,12,9,13,5,38,8,39,9,4]) false 8468 := B.inv v487 rfl
  have v490 : B.Cell (digits [8,38,9,39]) false 916 := B.inv v489 rfl
  have v491 : B.Cell (digits [5,8,38,9,39,4]) false 1116 := charged B (digits [5]) v490 rfl (by decide +kernel)
  have v492 : B.Cell (digits [8,12,9,13]) false 9584 := B.mul v488 v491 rfl
  have v493 : B.Cell (digits [12,8,13,9]) false 9584 := B.inv v492 rfl
  have v494 : B.Cell (digits [8,18,9,19]) false 1286 := B.inv v222 rfl
  have v495 : B.Cell (digits [19,8,18,9]) false 1344 := charged B (digits [19]) v494 rfl (by decide +kernel)
  have v496 : B.Cell (digits [18,21,5,2,19,8,18,9,3,4,20,19]) false 1796 := charged B (digits
        [18,21,5,2]) v495 rfl (by decide +kernel)
  have v497 : B.Cell (digits [18,21,5,2,8,3,4,20,1,19]) false 4815 := charged B (digits [18]) v326 rfl (by decide +kernel)
  have v498 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,1,19]) false 6611 := B.mul v496 v497 rfl
  have v499 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,19,1]) false 10769 := B.mul v498 v93 rfl
  have v500 : B.Cell (digits [0,18,21,5,2,19,0,18,3,4,20,19,7,1]) false 89641 := charged B (digits
        [0]) v208 rfl (by decide +kernel)
  have v501 : B.Cell (digits [18,21,5,2,19,8,0,18,3,4,20,19,7,1]) false 100410 := B.mul v499
        v500 rfl
  have v502 : B.Cell (digits [0,18,21,5,2,19,9,18,3,4,20,19]) false 10769 := B.inv v499 rfl
  have v503 : B.Cell (digits [18,21,5,2,19,9,18,3,4,20,19,0]) false 11915 := charged B (digits
        [18,21,5,2,19,9,18,3,4,20,19]) v502 rfl (by decide +kernel)
  have v504 : B.Cell (digits [0,6,18,21,5,2,19,9,18,3,4,20,19,0,7,1]) false 12041 := charged B
        (digits [0,6]) v503 rfl (by decide +kernel)
  have v505 : B.Cell (digits [18,21,5,2,19,8,0,9,18,3,4,20,19,0,7,1]) false 112451 := B.mul v501
        v504 rfl
  have v506 : B.Cell (digits [6,18,21,5,2,19,1,18,3,4,20,19]) false 89583 := B.inv v208 rfl
  have v507 : B.Cell (digits [18,21,5,2,19,1,18,3,4,20,19,6]) false 90661 := charged B (digits
        [18,21,5,2,19,1,18,3,4,20,19]) v506 rfl (by decide +kernel)
  have v508 : B.Cell (digits [0,6,1,18,21,5,2,19,1,18,3,4,20,19,6,0,7,1]) false 90845 := charged B
        (digits [0,6,1]) v507 rfl (by decide +kernel)
  have v509 : B.Cell (digits [18,21,5,2,19,8,0,9,1,18,3,4,20,19,6,0,7,1]) false 203296 := B.mul
        v505 v508 rfl
  have v510 : B.Cell (digits [0,6,1,7,18,21,5,2,19,0,8,1,9,18,3,4,20,19]) false 203296 := B.inv
        v509 rfl
  have v511 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,0,8,1,9]) false 203806 := charged B
        (digits [18,3,4,20,19]) v510 rfl (by decide +kernel)
  have v512 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 205782 := B.mul v511
        v343 rfl
  have v513 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,0,8,1,9]) false 178892 := charged B (digits
        [3,4,20]) v337 rfl (by decide +kernel)
  have v514 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 180868 := B.mul v513 v343 rfl
  have v515 : B.Cell (digits [6,4,26,5,11,7]) false 2092 := charged B (digits [6]) v305 rfl (by decide +kernel)
  have v516 : B.Cell (digits [4,6,26,5,11,7]) false 6172 := B.mul v153 v515 rfl
  have s225 : B.Cell (digits [4,7,5,6]) false 4148 := charged B (digits [7]) s94 rfl (by decide +kernel)
  have v517 : B.Cell (digits [4,7,5,6]) false 4148 := s225
  have v518 : B.Cell (digits [6,10,4,7,5,6,11,7]) false 4724 := charged B (digits [6,10]) v517 rfl (by decide +kernel)
  have v519 : B.Cell (digits [4,6,26,7,5,6,11,7]) false 10896 := B.mul v516 v518 rfl
  have v520 : B.Cell (digits [6,10,7,4,27,5,10,6,11,7]) false 2878 := charged B (digits [6,10,7])
        v313 rfl (by decide +kernel)
  have v521 : B.Cell (digits [4,6,26,7,27,5,10,6,11,7]) false 13774 := B.mul v519 v520 rfl
  have v522 : B.Cell (digits [6,10,7,11,4,26,6,27,7,5]) false 13774 := B.inv v521 rfl
  have v523 : B.Cell (digits [6,20,0,21,27,7]) false 656 := charged B (digits [6]) v323 rfl (by decide +kernel)
  have v524 : B.Cell (digits [20,8,0,21,27,7]) false 1268 := B.mul v216 v523 rfl
  have s226 : B.Cell (digits [6,20,9,21]) false 612 := B.inv v216 rfl
  have s227 : B.Cell (digits [20,9,21,6]) false 680 := charged B (digits [7]) s226 rfl (by decide +kernel)
  have v525 : B.Cell (digits [20,9,21,6]) false 680 := s227
  have v526 : B.Cell (digits [6,26,20,9,21,6,27,7]) false 958 := charged B (digits [6,26]) v525 rfl (by decide +kernel)
  have v527 : B.Cell (digits [20,8,0,9,21,6,27,7]) false 2226 := B.mul v524 v526 rfl
  have v528 : B.Cell (digits [20,1,21,26]) false 762 := charged B (digits [20,1,21]) v324 rfl (by decide +kernel)
  have v529 : B.Cell (digits [6,26,7,20,1,21,26,6,27,7]) false 1108 := charged B (digits [6,26,7])
        v528 rfl (by decide +kernel)
  have v530 : B.Cell (digits [20,8,0,9,1,21,26,6,27,7]) false 3334 := B.mul v527 v529 rfl
  have v531 : B.Cell (digits [6,26,7,27,20,0,8,1,9,21]) false 3334 := B.inv v530 rfl
  have v532 : B.Cell (digits [20,8,0,9,1,23,21]) false 2034 := charged B (digits [20]) v343 rfl (by decide +kernel)
  have v533 : B.Cell (digits [6,26,7,27,20,23,21]) false 5368 := B.mul v531 v532 rfl
  have v535 : B.Cell (digits [6,26,7,27,25]) false 6213 := B.mul v533 v534 rfl
  have v536 : B.Cell (digits [4,6,26,7,27,25,5]) false 6413 := charged B (digits [4]) v535 rfl (by decide +kernel)
  have v537 : B.Cell (digits [6,10,7,11,4,25,5]) false 20187 := B.mul v522 v536 rfl
  have v538 : B.Cell (digits [4,22,0,8,1,9,5]) false 2176 := charged B (digits [4]) v355 rfl (by decide +kernel)
  have v539 : B.Cell (digits [8,4,0,5,1,9]) false 72216 := charged B (digits [8]) v196 rfl (by decide +kernel)
  have v540 : B.Cell (digits [4,8,0,5,1,9]) false 74326 := B.mul v302 v539 rfl
  have v541 : B.Cell (digits [8,0,4,9,5,8,1,9]) false 2420 := charged B (digits [8,0]) v309 rfl (by decide +kernel)
  have v542 : B.Cell (digits [4,8,0,9,5,8,1,9]) false 76746 := B.mul v540 v541 rfl
  have s228 : B.Cell (digits [4,1,5,0]) false 72148 := charged B (digits [1]) s172 rfl (by decide +kernel)
  have v543 : B.Cell (digits [4,1,5,0]) false 72148 := s228
  have v544 : B.Cell (digits [8,0,9,4,1,5,0,8,1,9]) false 72458 := charged B (digits [8,0,9]) v543 rfl (by decide +kernel)
  have v545 : B.Cell (digits [4,8,0,9,1,5,0,8,1,9]) false 149204 := B.mul v542 v544 rfl
  have v546 : B.Cell (digits [4,22,5,0,8,1,9]) false 151380 := B.mul v538 v545 rfl
  have v547 : B.Cell (digits [4,22,5,23]) false 153356 := B.mul v546 v343 rfl
  have v548 : B.Cell (digits [22,4,23,5]) false 153356 := B.inv v547 rfl
  have v549 : B.Cell (digits [23,4,22,5]) false 153424 := charged B (digits [23]) v547 rfl (by decide +kernel)
  have v550 : B.Cell (digits [4,22,24,5,23,4,22,25,23,5]) false 154154 := charged B (digits
        [4,22,24,5]) v549 rfl (by decide +kernel)
  have v551 : B.Cell (digits [22,4,24,5,23,4,22,25,23,5]) false 307510 := B.mul v548 v550 rfl
  have v554 : B.Cell (digits [22,24,23,25,11]) false 2413 := B.mul v552 v553 rfl
  have v555 : B.Cell (digits [4,22,24,23,25,11,5]) false 2613 := charged B (digits [4]) v554 rfl (by decide +kernel)
  have v556 : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 310123 := B.mul v551 v555 rfl
  have s229 : B.Cell (digits [26,5,11,4]) false 1824 := B.inv v303 rfl
  have s230 : B.Cell (digits [5,11,4,26]) false 2034 := charged B (digits [27]) s229 rfl (by decide +kernel)
  have v557 : B.Cell (digits [5,11,4,26]) false 2034 := s230
  have v558 : B.Cell (digits [26,18,5,11,4,26,19,27]) false 2302 := charged B (digits [26,18]) v557 rfl (by decide +kernel)
  have v559 : B.Cell (digits [5,10,4,18,5,11,4,26,19,27]) false 4126 := B.mul v303 v558 rfl
  have v560 : B.Cell (digits [26,18,27,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false 4662 :=
        charged B (digits [26,18,27,19]) v559 rfl (by decide +kernel)
  have v561 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false
        8788 := B.mul v559 v560 rfl
  have v563 : B.Cell (digits [30,19,26,18,27,31,18,31]) false 2320 := charged B (digits [30,19]) v562 rfl (by decide +kernel)
  have v564 : B.Cell (digits [26,18,27,19,26,18,27,31,18,31]) false 4116 := B.mul v562 v563 rfl
  have v566 : B.Cell (digits [26,18,27,19,26,18,27,19]) true 6778 := B.mul v564 v565 rfl
  have v567 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,19]) true 15566 := B.mul v561
        v566 rfl
  have v568 : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 15766 := charged B
        (digits [4]) v567 rfl (by decide +kernel)
  have v569 : B.Cell (digits [4,18,5,10,4,19,5,11,4,18,5,10,4,19,5,11]) true 15766 := B.inv v568 rfl
  have v570 : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 17240 := charged B
        (digits [10,4,19,5,11]) v569 rfl (by decide +kernel)
  have v571 : B.Cell (digits [15,4,12,5,13]) false 3668 := charged B (digits [15]) v138 rfl (by decide +kernel)
  have v572 : B.Cell (digits [18,3,4,20,3,4,20,0,19,1,18,21,5,2,21,5,2,19]) false 5062 :=
        charged B (digits [18,3,4,20,3,4,20,19]) v93 rfl (by decide +kernel)
  have v573 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,19,9]) false 11279 := charged B (digits
        [18,3,4,20,19]) v502 rfl (by decide +kernel)
  have v574 : B.Cell (digits [8,18,21,5,2,19,7,18,3,4,20,19]) false 22326 := B.inv v223 rfl
  have v575 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,21,5,2,19,7,18,3,4,20,19]) false 33605
        := B.mul v573 v574 rfl
  have v576 : B.Cell (digits [18,3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,19,7]) false 34115 :=
        charged B (digits [18,3,4,20,19]) v575 rfl (by decide +kernel)
  have v577 : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 39177 := B.mul v572
        v576 rfl
  have v578 : B.Cell (digits [3,4,20,3,4,20,19,0,18,1,21,5,2,21,5,2]) false 5004 := charged B
        (digits [3,4,20,3,4,20]) v95 rfl (by decide +kernel)
  have v579 : B.Cell (digits [8,21,5,2,7,3,4,20]) false 19860 := B.inv v219 rfl
  have v580 : B.Cell (digits [3,4,20,0,21,5,2,21,5,2,7,3,4,20]) false 25011 := B.mul v365 v579 rfl
  have v581 : B.Cell (digits [3,4,20,3,4,20,0,21,5,2,21,5,2,7]) false 25405 := charged B (digits
        [3,4,20]) v580 rfl (by decide +kernel)
  have v582 : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 30409 := B.mul v578
        v581 rfl
  have v583 : B.Cell (digits [18,3,4,20,3,4,20,6,19,7,18,21,5,2,21,5,2,19]) false 1516 := charged B
        (digits [18,3,4,20,3,4,20,19]) v207 rfl (by decide +kernel)
  have v584 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,19,1]) false 90093 := charged B (digits
        [18,3,4,20,19]) v506 rfl (by decide +kernel)
  have v585 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,21,5,2,19,9,18,3,4,20,19]) false 100862
        := B.mul v584 v502 rfl
  have v586 : B.Cell (digits [18,3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,19,9]) false 101372 :=
        charged B (digits [18,3,4,20,19]) v585 rfl (by decide +kernel)
  have v587 : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 102888 := B.mul v583
        v586 rfl
  have v588 : B.Cell (digits [3,4,20,3,4,20,19,6,18,7,21,5,2,21,5,2]) false 1458 := charged B (digits
        [3,4,20,3,4,20]) v210 rfl (by decide +kernel)
  have v589 : B.Cell (digits [3,4,20,6,21,5,2,21,5,2,9,3,4,20]) false 89036 := B.mul v375 v329 rfl
  have v590 : B.Cell (digits [3,4,20,3,4,20,6,21,5,2,21,5,2,9]) false 89430 := charged B (digits
        [3,4,20]) v589 rfl (by decide +kernel)
  have v591 : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 90888 := B.mul v588
        v590 rfl
  have v592 : B.Cell (digits [0,18,6,19,7,1]) false 670 := charged B (digits [0]) v207 rfl (by decide +kernel)
  have v593 : B.Cell (digits [18,0,6,19,7,1]) false 4828 := B.mul v93 v592 rfl
  have v594 : B.Cell (digits [0,6,18,1,19,0,7,1]) false 4342 := charged B (digits [0,6]) v225 rfl (by decide +kernel)
  have v595 : B.Cell (digits [18,0,6,1,19,0,7,1]) false 9170 := B.mul v593 v594 rfl
  have s231 : B.Cell (digits [6,18,7,19]) false 612 := B.inv v207 rfl
  have s232 : B.Cell (digits [18,7,19,6]) false 680 := charged B (digits [7]) s231 rfl (by decide +kernel)
  have v596 : B.Cell (digits [18,7,19,6]) false 680 := s232
  have v597 : B.Cell (digits [0,6,1,18,7,19,6,0,7,1]) false 864 := charged B (digits [0,6,1]) v596 rfl (by decide +kernel)
  have v598 : B.Cell (digits [18,0,6,1,7,19,6,0,7,1]) false 10034 := B.mul v595 v597 rfl
  have v599 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,19,6,0,7,1,18,3,4,20,3,4,20,19]) false
        10938 := charged B (digits [18,21,5,2,21,5,2,19]) v598 rfl (by decide +kernel)
  have v600 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,19,7,18,3,4,20,19]) false 90093
        := charged B (digits [18,21,5,2,19]) v208 rfl (by decide +kernel)
  have v601 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,3,4,20,19,9]) false 112419 :=
        B.mul v600 v223 rfl
  have v602 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,19,9,18,3,4,20,19]) false 22836 :=
        charged B (digits [18,21,5,2,19]) v223 rfl (by decide +kernel)
  have v603 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1]) false 33605 :=
        B.mul v602 v499 rfl
  have v604 : B.Cell (digits [8,18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1,9]) false 33731 :=
        charged B (digits [8]) v603 rfl (by decide +kernel)
  have v605 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,18,3,4,20,3,4,20,19,1,9]) false 146150 :=
        B.mul v601 v604 rfl
  have v606 : B.Cell (digits [8,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) false 112419 :=
        B.inv v601 rfl
  have v607 : B.Cell (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8]) false 114285 :=
        charged B (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) v606 rfl (by decide +kernel)
  have v608 : B.Cell (digits [8,0,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8,1,9]) false 114469
        := charged B (digits [8,0]) v607 rfl (by decide +kernel)
  have v609 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,18,3,4,20,3,4,20,19,8,1,9]) false 260619
        := B.mul v605 v608 rfl
  have v610 : B.Cell (digits [0,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) false 33605 :=
        B.inv v603 rfl
  have v611 : B.Cell (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0]) false 35481 :=
        charged B (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) v610 rfl (by decide +kernel)
  have v612 : B.Cell (digits [8,0,9,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        35791 := charged B (digits [8,0,9]) v611 rfl (by decide +kernel)
  have v613 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        296410 := B.mul v609 v612 rfl
  have v614 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,0,8,1,9]) false 307348
        := B.mul v599 v613 rfl
  have v615 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 309324 :=
        B.mul v614 v343 rfl
  have v616 : B.Cell (digits [0,19,6,18,7,1]) false 728 := charged B (digits [0]) v210 rfl (by decide +kernel)
  have v617 : B.Cell (digits [19,0,6,18,7,1]) false 4944 := B.mul v95 v616 rfl
  have s233 : B.Cell (digits [19,1,18,0]) false 4274 := charged B (digits [1,19]) s14 rfl (by decide +kernel)
  have v619 : B.Cell (digits [19,1,18,0]) false 4274 := s233
  have v620 : B.Cell (digits [0,6,19,1,18,0,7,1]) false 4400 := charged B (digits [0,6]) v619 rfl (by decide +kernel)
  have v621 : B.Cell (digits [19,0,6,1,18,0,7,1]) false 9344 := B.mul v617 v620 rfl
  have s234 : B.Cell (digits [19,7,18,6]) false 738 := charged B (digits [7,19]) v207 rfl (by decide +kernel)
  have v623 : B.Cell (digits [19,7,18,6]) false 738 := s234
  have v624 : B.Cell (digits [0,6,1,19,7,18,6,0,7,1]) false 922 := charged B (digits [0,6,1]) v623 rfl (by decide +kernel)
  have v625 : B.Cell (digits [19,0,6,1,7,18,6,0,7,1]) false 10266 := B.mul v621 v624 rfl
  have v626 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,6,0,7,1,3,4,20,3,4,20]) false 11054
        := charged B (digits [21,5,2,21,5,2]) v625 rfl (by decide +kernel)
  have v627 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,7,3,4,20]) false 84639 := charged B (digits
        [21,5,2]) v204 rfl (by decide +kernel)
  have v628 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,3,4,20,9]) false 104499 := B.mul v627 v219 rfl
  have v629 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,9,3,4,20]) false 20254 := charged B (digits
        [21,5,2]) v219 rfl (by decide +kernel)
  have v630 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,3,4,20,1]) false 25011 := B.mul v629 v326 rfl
  have v631 : B.Cell (digits [8,21,5,2,21,5,2,6,3,4,20,3,4,20,1,9]) false 25137 := charged B (digits
        [8]) v630 rfl (by decide +kernel)
  have v632 : B.Cell (digits [21,5,2,21,5,2,0,6,3,4,20,3,4,20,1,9]) false 129636 := B.mul v628
        v631 rfl
  have v633 : B.Cell (digits [8,21,5,2,21,5,2,1,3,4,20,3,4,20]) false 104499 := B.inv v628 rfl
  have v634 : B.Cell (digits [21,5,2,21,5,2,1,3,4,20,3,4,20,8]) false 106133 := charged B (digits
        [21,5,2,21,5,2,1,3,4,20,3,4,20]) v633 rfl (by decide +kernel)
  have v635 : B.Cell (digits [8,0,21,5,2,21,5,2,1,3,4,20,3,4,20,8,1,9]) false 106317 := charged B
        (digits [8,0]) v634 rfl (by decide +kernel)
  have v636 : B.Cell (digits [21,5,2,21,5,2,0,6,1,3,4,20,3,4,20,8,1,9]) false 235953 := B.mul
        v632 v635 rfl
  have v637 : B.Cell (digits [0,21,5,2,21,5,2,7,3,4,20,3,4,20]) false 25011 := B.inv v630 rfl
  have v638 : B.Cell (digits [21,5,2,21,5,2,7,3,4,20,3,4,20,0]) false 26655 := charged B (digits
        [21,5,2,21,5,2,7,3,4,20,3,4,20]) v637 rfl (by decide +kernel)
  have v639 : B.Cell (digits [8,0,9,21,5,2,21,5,2,7,3,4,20,3,4,20,0,8,1,9]) false 26965 := charged B
        (digits [8,0,9]) v638 rfl (by decide +kernel)
  have v640 : B.Cell (digits [21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,0,8,1,9]) false 262918 :=
        B.mul v636 v639 rfl
  have v641 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,0,8,1,9]) false 273972
        := B.mul v626 v640 rfl
  have v642 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 275948 :=
        B.mul v641 v343 rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor
    · have b : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 89583 :=
        B.rest v208 rfl (by decide)
      have v := (good _ _).mp b
      change R 89583 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))))))))))) 1 at v
      change R 89583 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X 10)⁻¹ *
          (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,0,3,4,20,7]) false 84245 :=
        B.rest v204 rfl (by decide)
      have v := (good _ _).mp b
      change R 84245 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 84245 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 3))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          3))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 22326 :=
        B.rest v223 rfl (by decide)
      have v := (good _ _).mp b
      change R 22326 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))))))))))) 1 at v
      change R 22326 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X 10)⁻¹ *
          (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,6,3,4,20,9]) false 19860 :=
        B.rest v219 rfl (by decide)
      have v := (good _ _).mp b
      change R 19860 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          4)⁻¹ * (1))))))))) 1 at v
      change R 19860 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 4))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          4))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          4)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X
          2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ *
          (X 1))⁻¹ * ((X 9))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ *
          (X 1) * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) *
          (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 62090 :=
        B.rest v237 rfl (by decide)
      have v := (good _ _).mp b
      change R 62090 ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 62090 (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹) * ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹)⁻¹) 1
      have hw : (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) *
          ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹) =
          ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 62148 :=
        B.rest v239 rfl (by decide)
      have v := (good _ _).mp b
      change R 62148 ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 62148 (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹)⁻¹) 1
      have hw : (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)
          * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹)
          = ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,8,3,11]) false 1971 :=
        B.rest v240 rfl (by decide)
      have v := (good _ _).mp b
      change R 1971 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 1971 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,8,3,11]) false 1971 :=
        B.rest v240 rfl (by decide)
      have v := (good _ _).mp b
      change R 1971 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 1971 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 2559 :=
        B.rest v163 rfl (by decide)
      have v := (good _ _).mp b
      change R 2559 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 2559 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 2559 :=
        B.rest v163 rfl (by decide)
      have v := (good _ _).mp b
      change R 2559 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 2559 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 304469 :=
        B.rest v300 rfl (by decide)
      have v := (good _ _).mp b
      change R 304469 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
          0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          (1))))))))))))))))))))))) 1 at v
      change R 304469 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
          1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1) *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹
          * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 0))⁻¹) = ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * (1))))))))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 304469 :=
        B.rest v300 rfl (by decide)
      have v := (good _ _).mp b
      change R 304469 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
          0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          (1))))))))))))))))))))))) 1 at v
      change R 304469 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
          1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1) *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹
          * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 0))⁻¹) = ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * (1))))))))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
      have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
      have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 65982 :=
        B.rest v301 rfl (by decide)
      have v := (good _ _).mp b
      change R 65982 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
          at v
      change R 65982 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
      have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
          * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 65982 :=
        B.rest v301 rfl (by decide)
      have v := (good _ _).mp b
      change R 65982 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
          at v
      change R 65982 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
      have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
          * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,2,2]) false 2403 :=
        B.rest v31 rfl (by decide)
      have v := (good _ _).mp b
      change R 2403 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 2403 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 2403 :=
        B.rest v31 rfl (by decide)
      have v := (good _ _).mp b
      change R 2403 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 2403 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,6,3,7]) false 14594 :=
        B.rest v169 rfl (by decide)
      have v := (good _ _).mp b
      change R 14594 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 14594 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,6,3,7]) false 14594 :=
        B.rest v169 rfl (by decide)
      have v := (good _ _).mp b
      change R 14594 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 14594 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [8,10,9,11]) false 12064 :=
        B.rest v319 rfl (by decide)
      have v := (good _ _).mp b
      change R 12064 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 12064 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [8,10,9,11]) false 12064 :=
        B.rest v319 rfl (by decide)
      have v := (good _ _).mp b
      change R 12064 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 12064 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 418552 :=
        B.rest v415 rfl (by decide)
      have v := (good _ _).mp b
      change R 418552 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          0)⁻¹ * (1))))))))) 1 at v
      change R 418552 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
          * ((X 0)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 418552 :=
        B.rest v415 rfl (by decide)
      have v := (good _ _).mp b
      change R 418552 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          0)⁻¹ * (1))))))))) 1 at v
      change R 418552 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
          * ((X 0)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 362058 :=
        B.rest v424 rfl (by decide)
      have v := (good _ _).mp b
      change R 362058 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 362058 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
          (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
          0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 362058 :=
        B.rest v424 rfl (by decide)
      have v := (good _ _).mp b
      change R 362058 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 362058 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
          (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
          0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,14,5]) false 4922 :=
        B.rest v434 rfl (by decide)
      have v := (good _ _).mp b
      change R 4922 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 4922 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [15,4,14,5]) false 4922 :=
        B.rest v434 rfl (by decide)
      have v := (good _ _).mp b
      change R 4922 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 4922 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 38632 :=
        B.rest v473 rfl (by decide)
      have v := (good _ _).mp b
      change R 38632 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 38632 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 38632 :=
        B.rest v473 rfl (by decide)
      have v := (good _ _).mp b
      change R 38632 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 38632 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,13,15]) false 1836 :=
        B.rest v474 rfl (by decide)
      have v := (good _ _).mp b
      change R 1836 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
      change R 1836 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,13,15]) false 1836 :=
        B.rest v474 rfl (by decide)
      have v := (good _ _).mp b
      change R 1836 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
      change R 1836 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,0,5,1]) false 72090 :=
        B.rest v196 rfl (by decide)
      have v := (good _ _).mp b
      change R 72090 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
      change R 72090 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,0,5,1]) false 72090 :=
        B.rest v196 rfl (by decide)
      have v := (good _ _).mp b
      change R 72090 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
      change R 72090 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,6,5,7]) false 4080 :=
        B.rest v153 rfl (by decide)
      have v := (good _ _).mp b
      change R 4080 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 4080 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,6,5,7]) false 4080 :=
        B.rest v153 rfl (by decide)
      have v := (good _ _).mp b
      change R 4080 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 4080 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,8,5,9]) false 2110 :=
        B.rest v302 rfl (by decide)
      have v := (good _ _).mp b
      change R 2110 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 2110 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,8,5,9]) false 2110 :=
        B.rest v302 rfl (by decide)
      have v := (good _ _).mp b
      change R 2110 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 2110 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 9584 :=
        B.rest v493 rfl (by decide)
      have v := (good _ _).mp b
      change R 9584 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 9584 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 9584 :=
        B.rest v493 rfl (by decide)
      have v := (good _ _).mp b
      change R 9584 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 9584 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 205782 :=
        B.rest v512 rfl (by decide)
      have v := (good _ _).mp b
      change R 205782 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X
          0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ *
          (1)))))))))))))))) 1 at v
      change R 205782 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X
          0)⁻¹ * (X 3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) = ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 180868 :=
        B.rest v514 rfl (by decide)
      have v := (good _ _).mp b
      change R 180868 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) 1 at v
      change R 180868 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X
          10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 10)⁻¹
          * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) = ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X
          0)⁻¹ * ((X 3)⁻¹ * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
      have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
      have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 20187 :=
        B.rest v537 rfl (by decide)
      have v := (good _ _).mp b
      change R 20187 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
          (1)))))))) 1 at v
      change R 20187 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
          ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 20187 :=
        B.rest v537 rfl (by decide)
      have v := (good _ _).mp b
      change R 20187 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
          (1)))))))) 1 at v
      change R 20187 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
          ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹) 1
      have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹) 1
      have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 310123 :=
        B.rest v556 rfl (by decide)
      have v := (good _ _).mp b
      change R 310123 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ *
          ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
      change R 310123 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
          ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
          2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 310123 :=
        B.rest v556 rfl (by decide)
      have v := (good _ _).mp b
      change R 310123 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ *
          ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
      change R 310123 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
          ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
          2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) *
          (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
      have hw : (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) * (X
          2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X
          9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
      have hw : (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9)⁻¹ *
          (X 2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 15766 :=
        B.rest v568 rfl (by decide)
      have v := (odd _ _).mp b
      change R 15766 ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X
          2)⁻¹ * ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ *
          (1))))))))))))))))) j at v
      change R 15766 (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)
          * ((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) j
      have hw : (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X
          5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = ((X 5) *
          ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5) * ((X 2)
          * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * (1))))))))))))))))) :=
          by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 17240 :=
        B.rest v570 rfl (by decide)
      have v := (odd _ _).mp b
      change R 17240 ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X
          2)⁻¹ * ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ *
          (1))))))))))))))))) j at v
      change R 17240 (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹)
          * ((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) j
      have hw : (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X
          5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = ((X 5) *
          ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5) * ((X 2)
          * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * (1))))))))))))))))) :=
          by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 3668 :=
        B.rest v571 rfl (by decide)
      have v := (good _ _).mp b
      change R 3668 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 3668 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 3668 :=
        B.rest v571 rfl (by decide)
      have v := (good _ _).mp b
      change R 3668 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 3668 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,39]) false 502 :=
        B.rest v126 rfl (by decide)
      have v := (good _ _).mp b
      change R 502 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 502 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,39]) false 502 :=
        B.rest v126 rfl (by decide)
      have v := (good _ _).mp b
      change R 502 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 502 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
          2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X
          2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ *
          (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X
          1))⁻¹ * ((X 9))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) *
          ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1)
          * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9)
          * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X
          9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 39177 :=
        B.rest v577 rfl (by decide)
      have v := (good _ _).mp b
      change R 39177 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0)
          * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 39177 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹
          * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
          ((X 3))⁻¹) 1
      have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          3))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 30409 :=
        B.rest v582 rfl (by decide)
      have v := (good _ _).mp b
      change R 30409 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
          0) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹
          * (1))))))))))))))))) 1 at v
      change R 30409 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0)) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) *
          (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹
          * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0)) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X
          9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 9) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 102888 :=
        B.rest v587 rfl (by decide)
      have v := (good _ _).mp b
      change R 102888 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3)
          * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 102888 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹
          * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
          ((X 4))⁻¹) 1
      have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          4))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 90888 :=
        B.rest v591 rfl (by decide)
      have v := (good _ _).mp b
      change R 90888 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
          3) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 4)⁻¹
          * (1))))))))))))))))) 1 at v
      change R 90888 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3)) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) *
          (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 4))⁻¹) 1
      have hw : (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹
          * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3)) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X
          9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 4))⁻¹) = ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3) * ((X 9) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 4)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 309324 :=
        B.rest v615 rfl (by decide)
      have v := (good _ _).mp b
      change R 309324 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2)
          * ((X 10) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
      change R 309324 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
          2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)⁻¹)
          * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X
          1) * (X 9)⁻¹)⁻¹ * ((X 11))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ *
          (X 1) * (X 9)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)⁻¹) * ((X
          9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X
          9)⁻¹)⁻¹ * ((X 11))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ *
          ((X 1) * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹
          * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 275948 :=
        B.rest v642 rfl (by decide)
      have v := (good _ _).mp b
      change R 275948 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ *
          ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹
          * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
      change R 275948 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
          ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 11))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X 0)
          * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ *
          (X 2)⁻¹ * (X 1))⁻¹ * ((X 11))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹
          * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X
          2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v

  · have q := (good _ _).mp v297
    change R 104408 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * 1))))))))))))))))))) 1 at q
    simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc] using q
  · have q := (good _ _).mp v101
    change R 10736 ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 0)⁻¹ * 1)))) 1 at q
    simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc] using q
  · have q := (good _ _).mp v93
    change R 4158 ((X 9) * ((X 0) * ((X 9)⁻¹ * ((X 0)⁻¹ * 1)))) 1 at q
    simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc] using q
  · have q := (good _ _).mp v82
    change R 35108 ((X 9) * ((X 1) * ((X 9)⁻¹ * ((X 1)⁻¹ * 1)))) 1 at q
    simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc] using q

theorem flags {d k : ℕ} {η : ℝ} {Z : Rect d k}
    {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Moves Z η (RushWing.fee i) (X i) (Y i)) (he : 0 ≤ η)
    (h : RushWing.Inputs (Bound Z η) X (-1)) :
    Local (Bound Z η) X (-1) :=
  derive X (weightedBook m he) (-1) (Bound Z η) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) h

#print axioms flags
end
end MIPStar.Connes.Phase3Wing.WispFlags
