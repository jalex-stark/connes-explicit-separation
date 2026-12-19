import Connes.Phase3Gap.Fare
import Connes.Phase3Gap.RillBraid

/-! Reuse the signed reductions with the sum of the actual generator
costs on each conjugating word. All subsequent bounds are kernel checked. -/
namespace MIPStar.Connes.Phase3Gap.CruxFlags
open Square Crest Braid Fare
open Fuse (digits)
noncomputable section
set_option maxRecDepth 32768

/-- Keep the word identity and its numeric charge as separate obligations. -/
theorem charged {G : Type} [Group G] {X : Fin 20 → G} (B : Book X LaneBraid.fee)
    {u w : Fuse.Code 20} {f : Bool} {a b : ℕ} (z : Fuse.Code 20) (x : B.Cell u f a)
    (e : Fuse.clean (z++u++Fuse.back z) = Fuse.clean w)
    (c : a+2*fare LaneBraid.fee z = b) : B.Cell w f b := by
  subst b
  exact B.act z x e

variable {G : Type} [Group G]

structure Large (R : ℕ → G → G → Prop) (X : Fin 48 → G) (j : G) : Prop where
  c0 : R 8810 ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R 4467 ((X 27) * (X 24) * (X 27)⁻¹ * (X 28)⁻¹) 1
  c2 : R 30844 ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c3 : R 29156 ((X 27) * (X 28) * (X 27)⁻¹ * (X 29)⁻¹) 1
  c4 : R 0 ((X 3) * (X 10) * (X 27)⁻¹ * (X 10)⁻¹) 1
  c5 : R 0 ((X 27) * (X 34) * (X 3)⁻¹ * (X 34)⁻¹) 1
  c6 : R 51893 ((X 10) * (X 41) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c7 : R 52109 ((X 34) * (X 17) * (X 34)⁻¹ * (X 41)⁻¹) 1
  c8 : R 241 ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c9 : R 241 ((X 25) * (X 29) * (X 25)⁻¹ * (X 30)⁻¹) 1
  c10 : R 298 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c11 : R 298 ((X 25) * (X 26) * (X 25)⁻¹ * (X 31)⁻¹) 1
  c12 : R 107830 ((X 17) * (X 17) * (X 17) * (X 0)⁻¹) 1
  c13 : R 107830 ((X 41) * (X 41) * (X 41) * (X 24)⁻¹) 1
  c14 : R 0 ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c15 : R 0 ((X 24) * (X 24) * (X 24) * (X 42)⁻¹) 1
  c16 : R 24288 ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c17 : R 24288 ((X 42) * (X 42) * (X 41) * (X 25)⁻¹) 1
  c18 : R 301 ((X 1) * (X 1) * (X 1)) 1
  c19 : R 301 ((X 25) * (X 25) * (X 25)) 1
  c20 : R 6230 ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c21 : R 6230 ((X 25) * (X 28) * (X 25)⁻¹ * (X 28)⁻¹) 1
  c22 : R 210 ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c23 : R 210 ((X 29) * (X 30) * (X 29)⁻¹ * (X 30)⁻¹) 1
  c24 : R 0 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c25 : R 0 ((X 28) * (X 24) * (X 28)⁻¹ * (X 43)⁻¹) 1
  c26 : R 29854 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c27 : R 29854 ((X 35)⁻¹ * (X 24) * (X 35) * (X 24)⁻¹) 1
  c28 : R 49380 ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c29 : R 49380 ((X 35) * (X 28) * (X 35)⁻¹ * (X 28)⁻¹) 1
  c30 : R 0 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c31 : R 0 ((X 31) * (X 26) * (X 31)⁻¹ * (X 44)⁻¹) 1
  c32 : R 6262 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c33 : R 6262 ((X 32)⁻¹ * (X 26) * (X 32) * (X 26)⁻¹) 1
  c34 : R 0 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c35 : R 0 ((X 25) * (X 32) * (X 25)⁻¹ * (X 33)⁻¹) 1
  c36 : R 21607 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c37 : R 21607 ((X 33) * (X 32) * (X 33)⁻¹ * (X 45)⁻¹) 1
  c38 : R 232 ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c39 : R 232 ((X 31) * (X 32) * (X 31)⁻¹ * (X 32)⁻¹) 1
  c40 : R 190 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c41 : R 190 ((X 26) * (X 24) * (X 26)⁻¹ * (X 24)⁻¹) 1
  c42 : R 24368 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c43 : R 24368 ((X 26) * (X 28) * (X 26)⁻¹ * (X 28)⁻¹) 1
  c44 : R 198 ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c45 : R 198 ((X 26) * (X 29) * (X 26)⁻¹ * (X 29)⁻¹) 1
  c46 : R 241 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c47 : R 241 ((X 31) * (X 29) * (X 31)⁻¹ * (X 29)⁻¹) 1
  c48 : R 0 ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c49 : R 0 ((X 26) * (X 30) * (X 26)⁻¹ * (X 39)⁻¹) 1
  c50 : R 32210 ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c51 : R 12794 ((X 27)⁻¹ * (X 35) * (X 27) * (X 36)⁻¹) 1
  c52 : R 0 ((X 6) * (X 4) * (X 23)⁻¹) 1
  c53 : R 0 ((X 30) * (X 28) * (X 47)⁻¹) 1
  c54 : R 53141 ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c55 : R 53141 ((X 28) * (X 30) * (X 47)⁻¹ * (X 37)⁻¹) 1
  c56 : R 0 ((X 13) * (X 12) * (X 22)⁻¹) 1
  c57 : R 0 ((X 37) * (X 36) * (X 46)⁻¹) 1
  c58 : R 6985 ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c59 : R 6985 ((X 36) * (X 37) * (X 46)⁻¹ * (X 39)⁻¹) 1
  c60 : R 0 ((X 2) * (X 10) * (X 26)⁻¹ * (X 14)⁻¹) 1
  c61 : R 0 ((X 26) * (X 34) * (X 2)⁻¹ * (X 38)⁻¹) 1
  c62 : R 0 ((X 6) * (X 14) * (X 30)⁻¹ * (X 16)⁻¹) 1
  c63 : R 0 ((X 30) * (X 38) * (X 6)⁻¹ * (X 40)⁻¹) 1
  c64 : R 3930 ((X 16) * (X 38) * (X 40)⁻¹ * (X 14)⁻¹) j
  c65 : R 4370 ((X 40) * (X 14) * (X 16)⁻¹ * (X 38)⁻¹) j
  c66 : R 0 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c67 : R 0 ((X 35)⁻¹ * (X 24) * (X 43)⁻¹) 1
  c68 : R 501 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c69 : R 501 ((X 32)⁻¹ * (X 26) * (X 44)⁻¹) 1
  c70 : R 445 ((X 7) * (X 8) * (X 21)⁻¹) 1
  c71 : R 445 ((X 31) * (X 32) * (X 45)⁻¹) 1
  c72 : R 0 ((X 3) * (X 3) * (X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 10)⁻¹) 1
  c73 : R 0 ((X 27) * (X 27) * (X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 34)⁻¹) 1
  c74 : R 31085 ((X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 24) * (X 27) * (X 27) * (X 10)⁻¹ * (X 4)⁻¹) 1
  c75 : R 33860 ((X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 0) * (X 3) * (X 3) * (X 34)⁻¹ * (X 28)⁻¹) 1
  c76 : R 16374 ((X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 28) * (X 27) * (X 27) * (X 10)⁻¹ * (X 5)⁻¹) 1
  c77 : R 6462 ((X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 4) * (X 3) * (X 3) * (X 34)⁻¹ * (X 29)⁻¹) 1
  c78 : R 167418 ((X 3) * (X 3) * (X 34)⁻¹ * (X 35) * (X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 12)⁻¹) 1
  c79 : R 140386 ((X 27) * (X 27) * (X 10)⁻¹ * (X 11) * (X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 36)⁻¹) 1

structure Local (R : ℕ → G → G → Prop) (X : Fin 20 → G) (j : G) : Prop extends Large R (restore X) j where
  t0 : R 35139 ((X 0)^19) 1
  t1 : R 3664 ((X 1)*(X 0)*(X 1)⁻¹*(X 0)⁻¹) 1
  t2 : R 3057 ((X 9)*(X 0)*(X 9)⁻¹*(X 0)⁻¹) 1
  t3 : R 29387 ((X 9)*(X 1)*(X 9)⁻¹*(X 1)⁻¹) 1

  t4 : R 38264 ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹ * (X 0) * (X 9) * (X 1)⁻¹ * (X 2) * (X 10) * (X 1)⁻¹ * (X 2) * (X 10) * (X 9)⁻¹ * (X 4)⁻¹) 1
  t5 : R 33801 ((X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 0) * (X 1)⁻¹ * (X 2) * (X 10) * (X 1)⁻¹ * (X 2) * (X 10) * (X 4)⁻¹) 1
  t6 : R 1515 ((X 9) * (X 1)⁻¹ * (X 2) * (X 10) * (X 0) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹ * (X 4)⁻¹) 1
  t7 : R 4348 ((X 1)⁻¹ * (X 2) * (X 10) * (X 9)⁻¹ * (X 0) * (X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 4)⁻¹) 1

set_option maxHeartbeats 22000000 in
theorem derive {G : Type} [Group G] (X : Fin 20 → G) (B : Book X LaneBraid.fee) (j : G)
    (R : ℕ → G → G → Prop) (good : ∀ r p, B.defect false r p ↔ R r p 1)
    (odd : ∀ r p, B.defect true r p ↔ R r p j) (h : RillBraid.Inputs R X j) :
    Local R X j := by
  have v0 : B.Cell (digits [32,32,32,1]) false 329 := by
    apply (good _ _).mpr
    change R 329 ((X 16) * ((X 16) * ((X 16) * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c7
  have v1 : B.Cell (digits [0,33,33,33]) false 329 := B.inv v0 rfl
  have v2 : B.Cell (digits [18,0,33,33,33,19]) false 545 := charged B (digits [18]) v1 rfl (by decide +kernel)
  have v3 : B.Cell (digits [1,32,32,32]) false 385 := charged B (digits [1]) v0 rfl (by decide +kernel)
  have v4 : B.Cell (digits [18,32,32,32,19,1,32,32,32,18,33,33,33,19]) false 985 := charged B
        (digits [18,32,32,32,19]) v3 rfl (by decide +kernel)
  have v5 : B.Cell (digits [18,0,19,1,32,32,32,18,33,33,33,19]) false 1530 := B.mul v2 v4 rfl
  have v6 : B.Cell (digits [18,32,19,33]) false 453 := by
    apply (good _ _).mpr
    change R 453 ((X 9) * ((X 16) * ((X 9)⁻¹ * ((X 16)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c3
  have v7 : B.Cell (digits [32,18,32,19,33,33]) false 509 := charged B (digits [32]) v6 rfl (by decide +kernel)
  have v8 : B.Cell (digits [18,32,32,19,33,33]) false 962 := B.mul v6 v7 rfl
  have v9 : B.Cell (digits [32,32,18,32,19,33,33,33]) false 565 := charged B (digits [32,32]) v6 rfl (by decide +kernel)
  have v10 : B.Cell (digits [18,32,32,32,19,33,33,33]) false 1527 := B.mul v8 v9 rfl
  have v11 : B.Cell (digits [18,0,19,1]) false 3057 := B.mul v5 v10 rfl
  have v12 : B.Cell (digits [0,18,1,19]) false 3057 := B.inv v11 rfl
  have v13 : B.Cell (digits [19,0,18,1]) false 3273 := charged B (digits [19]) v12 rfl (by decide +kernel)
  have v14 : B.Cell (digits [18,21,5,2,19,0,18,1,3,4,20,19]) false 3667 := charged B (digits
        [18,21,5,2]) v13 rfl (by decide +kernel)
  have v15 : B.Cell (digits [34,32,34,3]) false 547 := by
    apply (good _ _).mpr
    change R 547 ((X 17) * ((X 16) * ((X 17) * ((X 1)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c9
  have v16 : B.Cell (digits [2,35,33,35]) false 547 := B.inv v15 rfl
  have v17 : B.Cell (digits [0,0,0,35]) false 312 := by
    apply (good _ _).mpr
    change R 312 ((X 0) * ((X 0) * ((X 0) * ((X 17)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c8
  have v18 : B.Cell (digits [34,1,1,1]) false 312 := B.inv v17 rfl
  have v19 : B.Cell (digits [32,32,32,0,33,33,33,33,33,33]) false 497 := charged B (digits
        [32,32,32]) v1 rfl (by decide +kernel)
  have v20 : B.Cell (digits [0,0,33,33,33,33,33,33]) false 826 := B.mul v1 v19 rfl
  have v21 : B.Cell (digits [32,32,32,32,32,32,0,33,33,33,33,33,33,33,33,33]) false 665 := charged B
        (digits [32,32,32,32,32,32]) v1 rfl (by decide +kernel)
  have v22 : B.Cell (digits [0,0,0,33,33,33,33,33,33,33,33,33]) false 1491 := B.mul v20 v21 rfl
  have v23 : B.Cell (digits [34,33,33,33,33,33,33,33,33,33]) false 1803 := B.mul v18 v22 rfl
  have v24 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,34,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 2363 := charged B (digits [32,32,32,32,32,32,32,32,32,32])
        v23 rfl (by decide +kernel)
  have v25 : B.Cell (digits
        [34,32,34,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 4166 := B.mul
        v23 v24 rfl
  have v26 : B.Cell (digits [2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false
        4713 := B.mul v16 v25 rfl
  have v27 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33]) false 1393 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v1 rfl (by decide +kernel)
  have v28 : B.Cell (digits [2,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33]) false 6106 := B.mul v26 v27 rfl
  have v29 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3]) false
        4713 := B.inv v26 rfl
  have v30 : B.Cell (digits [3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false
        4779 := charged B (digits [3]) v29 rfl (by decide +kernel)
  have v31 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         3,33,33,33]) false 6011 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v30 rfl (by decide +kernel)
  have v32 : B.Cell (digits [2,0,3,33,33,33]) false 12117 := B.mul v28 v31 rfl
  have step0 : B.Cell (digits [32,0,33,33,33,33]) false 385 := charged B (digits [32]) v1 rfl (by decide +kernel)
  have step1 : B.Cell (digits [32,0,33,1]) false 714 := B.mul step0 v0 rfl
  have step2 : B.Cell (digits [0,0,0,0,35,1]) false 368 := charged B (digits [0]) v17 rfl (by decide +kernel)
  have step3 : B.Cell (digits [34,0,35,1]) false 680 := B.mul v18 step2 rfl
  have step4 : B.Cell (digits [34,32,34,0,35,1,33,35]) false 928 := charged B (digits [34,32]) step3 rfl (by decide +kernel)
  have step5 : B.Cell (digits [34,32,0,33,1,35]) false 906 := charged B (digits [34]) step1 rfl (by decide +kernel)
  have step6 : B.Cell (digits [34,32,34,0,35,33,1,35]) false 1834 := B.mul step4 step5 rfl
  have step7 : B.Cell (digits [34,32,34,0,35,33,35,1]) false 2514 := B.mul step6 step3 rfl
  have step8 : B.Cell (digits [0,34,32,34,3,1]) false 603 := charged B (digits [0]) v15 rfl (by decide +kernel)
  have step9 : B.Cell (digits [2,0,35,33,35,1]) false 3061 := B.mul v16 step7 rfl
  have v33 : B.Cell (digits [2,0,3,1]) false 3664 := B.mul step9 step8 rfl
  have v34 : B.Cell (digits [21,5,2,0,3,1,4,20]) false 3776 := charged B (digits [21,5]) v33 rfl (by decide +kernel)
  have v35 : B.Cell (digits [4,0,5,1]) false 190 := by
    apply (good _ _).mpr
    change R 190 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c17
  have v36 : B.Cell (digits [0,4,1,5]) false 190 := B.inv v35 rfl
  have v37 : B.Cell (digits [5,0,4,1]) false 246 := charged B (digits [5]) v36 rfl (by decide +kernel)
  have v38 : B.Cell (digits [21,5,0,4,1,20]) false 302 := charged B (digits [21]) v37 rfl (by decide +kernel)
  have v39 : B.Cell (digits [21,5,2,0,3,4,1,20]) false 4078 := B.mul v34 v38 rfl
  have v40 : B.Cell (digits [20,6,21,1]) false 333 := by
    apply (good _ _).mpr
    change R 333 ((X 10) * ((X 3) * ((X 10)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c0
  have v41 : B.Cell (digits [0,20,7,21]) false 333 := B.inv v40 rfl
  have v42 : B.Cell (digits [21,0,20,7]) false 389 := charged B (digits [21]) v41 rfl (by decide +kernel)
  have v43 : B.Cell (digits [21,5,2,0,3,4,20,7]) false 4467 := B.mul v39 v42 rfl
  have v44 : B.Cell (digits [18,21,5,2,0,3,4,20,7,19]) false 4683 := charged B (digits [18]) v43 rfl (by decide +kernel)
  have v45 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,7,19]) false 8350 := B.mul v14 v44 rfl
  have v46 : B.Cell (digits [18,6,19,7]) false 460 := by
    apply (good _ _).mpr
    change R 460 ((X 9) * ((X 3) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c13
  have v47 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 8810 := B.mul v45 v46 rfl
  have v48 : B.Cell (digits [6,18,7,19]) false 460 := B.inv v46 rfl
  have v49 : B.Cell (digits [19,6,18,7]) false 676 := charged B (digits [19]) v48 rfl (by decide +kernel)
  have v50 : B.Cell (digits [18,21,5,2,19,6,18,7,3,4,20,19]) false 1070 := charged B (digits
        [18,21,5,2]) v49 rfl (by decide +kernel)
  have v51 : B.Cell (digits [16,16,3]) false 289 := by
    apply (good _ _).mpr
    change R 289 ((X 8) * ((X 8) * ((X 1)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c18
  have v52 : B.Cell (digits [2,17,17]) false 289 := B.inv v51 rfl
  have v53 : B.Cell (digits [17,17,2]) false 425 := charged B (digits [17,17]) v52 rfl (by decide +kernel)
  have v54 : B.Cell (digits [2,6,17,17,2,7,3]) false 625 := charged B (digits [2,6]) v53 rfl (by decide +kernel)
  have v55 : B.Cell (digits [16,16,6,17,17,2,7,3]) false 914 := B.mul v51 v54 rfl
  have v56 : B.Cell (digits [2,6,3,16,16,7,17,17]) false 914 := B.inv v55 rfl
  have v57 : B.Cell (digits [16,0,17,7]) false 340 := by
    apply (good _ _).mpr
    change R 340 ((X 8) * ((X 0) * ((X 8)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c5
  have v58 : B.Cell (digits [6,16,1,17]) false 340 := B.inv v57 rfl
  have v59 : B.Cell (digits [16,6,16,1,17,17]) false 408 := charged B (digits [16]) v58 rfl (by decide +kernel)
  have v60 : B.Cell (digits [2,0,17,17,2,1,3]) false 547 := charged B (digits [2,0]) v53 rfl (by decide +kernel)
  have v61 : B.Cell (digits [16,16,0,17,17,2,1,3]) false 836 := B.mul v51 v60 rfl
  have v62 : B.Cell (digits [16,6,17,2,1,3]) false 1244 := B.mul v59 v61 rfl
  have v63 : B.Cell (digits [16,6,17,1]) false 4908 := B.mul v62 v33 rfl
  have v64 : B.Cell (digits [16,16,6,17,1,17]) false 4976 := charged B (digits [16]) v63 rfl (by decide +kernel)
  have v65 : B.Cell (digits [2,6,3,16,1,17]) false 5890 := B.mul v56 v64 rfl
  have v66 : B.Cell (digits [2,6,3,7]) false 6230 := B.mul v65 v57 rfl
  have v67 : B.Cell (digits [21,5,2,6,3,7,4,20]) false 6342 := charged B (digits [21,5]) v66 rfl (by decide +kernel)
  have v68 : B.Cell (digits [16,4,17,14]) false 379 := by
    apply (good _ _).mpr
    change R 379 ((X 8) * ((X 2) * ((X 8)⁻¹ * ((X 7) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c20
  have v69 : B.Cell (digits [15,16,6,17,1,14]) false 5016 := charged B (digits [15]) v63 rfl (by decide +kernel)
  have v70 : B.Cell (digits [16,4,6,17,1,14]) false 5395 := B.mul v68 v69 rfl
  have v71 : B.Cell (digits [15,16,5,17]) false 379 := B.inv v68 rfl
  have v72 : B.Cell (digits [16,5,17,15]) false 571 := charged B (digits [16,5,17]) v71 rfl (by decide +kernel)
  have v73 : B.Cell (digits [15,0,16,5,17,15,1,14]) false 735 := charged B (digits [15,0]) v72 rfl (by decide +kernel)
  have v74 : B.Cell (digits [16,4,6,5,17,15,1,14]) false 6130 := B.mul v70 v73 rfl
  have v75 : B.Cell (digits [0,16,7,17]) false 4908 := B.inv v63 rfl
  have v76 : B.Cell (digits [16,7,17,0]) false 5178 := charged B (digits [16,7,17]) v75 rfl (by decide +kernel)
  have v77 : B.Cell (digits [15,0,14,16,7,17,0,15,1,14]) false 5450 := charged B (digits [15,0,14])
        v76 rfl (by decide +kernel)
  have v78 : B.Cell (digits [16,4,6,5,7,17,0,15,1,14]) false 11580 := B.mul v74 v77 rfl
  have v79 : B.Cell (digits [4,12,5,39]) false 180 := by
    apply (good _ _).mpr
    change R 180 ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 19)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c19
  have v80 : B.Cell (digits [14,12,39]) false 213 := by
    apply (good _ _).mpr
    change R 213 ((X 7) * ((X 6) * ((X 19)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c30
  have v81 : B.Cell (digits [38,13,15]) false 213 := B.inv v80 rfl
  have v82 : B.Cell (digits [4,12,5,13,15]) false 393 := B.mul v79 v81 rfl
  have v83 : B.Cell (digits [14,12,4,13,5]) false 393 := B.inv v82 rfl
  have v84 : B.Cell (digits [12,4,13,5,14]) false 637 := charged B (digits [12,4,13,5]) v83 rfl (by decide +kernel)
  have v85 : B.Cell (digits [14,0,12,4,13,5,14,1,15]) false 801 := charged B (digits [14,0]) v84 rfl (by decide +kernel)
  have v86 : B.Cell (digits [4,12,5,13,0,12,4,13,5,14,1,15]) false 1194 := B.mul v82 v85 rfl
  have v87 : B.Cell (digits [14,0,15,4,12,5,13,1,12,4,13,5]) false 1194 := B.inv v86 rfl
  have v88 : B.Cell (digits [2,4,3,13]) false 298 := by
    apply (good _ _).mpr
    change R 298 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c16
  have v89 : B.Cell (digits [12,2,0,3,1,13]) false 3730 := charged B (digits [12]) v33 rfl (by decide +kernel)
  have v90 : B.Cell (digits [2,4,0,3,1,13]) false 4028 := B.mul v88 v89 rfl
  have v91 : B.Cell (digits [12,2,5,3]) false 298 := B.inv v88 rfl
  have v92 : B.Cell (digits [2,5,3,12]) false 486 := charged B (digits [2,5,3]) v91 rfl (by decide +kernel)
  have v93 : B.Cell (digits [12,0,2,5,3,12,1,13]) false 608 := charged B (digits [12,0]) v92 rfl (by decide +kernel)
  have v94 : B.Cell (digits [2,4,0,5,3,12,1,13]) false 4636 := B.mul v90 v93 rfl
  have v95 : B.Cell (digits [0,2,1,3]) false 3664 := B.inv v33 rfl
  have v96 : B.Cell (digits [2,1,3,0]) false 3852 := charged B (digits [2,1,3]) v95 rfl (by decide +kernel)
  have v97 : B.Cell (digits [12,0,13,2,1,3,0,12,1,13]) false 4040 := charged B (digits [12,0,13])
        v96 rfl (by decide +kernel)
  have v98 : B.Cell (digits [2,4,0,5,1,3,0,12,1,13]) false 8676 := B.mul v94 v97 rfl
  have v99 : B.Cell (digits [12,0,13,1,2,0,4,1,5,3]) false 8676 := B.inv v98 rfl
  have v100 : B.Cell (digits [2,4,0,5,1,3]) false 256 := charged B (digits [2]) v35 rfl (by decide +kernel)
  have v101 : B.Cell (digits [12,0,13,1]) false 8932 := B.mul v99 v100 rfl
  have v102 : B.Cell (digits [0,12,1,13]) false 8932 := B.inv v101 rfl
  have v103 : B.Cell (digits [4,0,12,1,13,5]) false 8988 := charged B (digits [4]) v102 rfl (by decide +kernel)
  have v104 : B.Cell (digits [0,4,12,1,13,5]) false 9178 := B.mul v36 v103 rfl
  have v105 : B.Cell (digits [0,5,1,4]) false 358 := charged B (digits [0,5,1]) v35 rfl (by decide +kernel)
  have v106 : B.Cell (digits [4,12,0,5,1,4,13,5]) false 480 := charged B (digits [4,12]) v105 rfl (by decide +kernel)
  have v107 : B.Cell (digits [0,4,12,5,1,4,13,5]) false 9658 := B.mul v104 v106 rfl
  have v108 : B.Cell (digits [0,13,1,12]) false 9110 := charged B (digits [0,13,1]) v101 rfl (by decide +kernel)
  have v109 : B.Cell (digits [4,12,5,0,13,1,12,4,13,5]) false 9288 := charged B (digits [4,12,5])
        v108 rfl (by decide +kernel)
  have v110 : B.Cell (digits [0,4,12,5,13,1,12,4,13,5]) false 18946 := B.mul v107 v109 rfl
  have v111 : B.Cell (digits [4,12,5,13,0,12,4,13,5,1]) false 18946 := B.inv v110 rfl
  have v112 : B.Cell (digits [14,0,15,1]) false 20140 := B.mul v87 v111 rfl
  have v113 : B.Cell (digits [0,14,1,15]) false 20140 := B.inv v112 rfl
  have v114 : B.Cell (digits [15,0,14,1]) false 20248 := charged B (digits [15]) v113 rfl (by decide +kernel)
  have v115 : B.Cell (digits [16,4,6,5,7,17]) false 31828 := B.mul v78 v114 rfl
  have swap0 : B.Cell (digits [12,2,5,3]) false 298 := B.inv v88 rfl
  have swap1 : B.Cell (digits [2,4,3,13]) false 298 := B.inv swap0 rfl
  have swap2 : B.Cell (digits [13,2,4,3]) false 364 := charged B (digits [13]) swap1 rfl (by decide +kernel)
  have swap3 : B.Cell (digits [2,4,0,3,13,2,4,1,5,3]) false 608 := charged B (digits [2,4,0,3]) swap2 rfl (by decide +kernel)
  have swap4 : B.Cell (digits [12,2,0,3,13,2,4,1,5,3]) false 906 := B.mul swap0 swap3 rfl
  have swap5 : B.Cell (digits [2,4,0,5,1,3]) false 256 := charged B (digits [2]) v35 rfl (by decide +kernel)
  have swap6 : B.Cell (digits [12,2,0,3,13,2,1,3]) false 1162 := B.mul swap4 swap5 rfl
  have swap7 : B.Cell (digits [4,2,0,3,1,5]) false 3720 := charged B (digits [4]) v33 rfl (by decide +kernel)
  have swap8 : B.Cell (digits [4,2,0,3,5,1]) false 3910 := B.mul swap7 v35 rfl
  have swap9 : B.Cell (digits [0,2,1,3]) false 3664 := B.inv v33 rfl
  have swap10 : B.Cell (digits [4,2,0,3,5,2,1,3]) false 7574 := B.mul swap8 swap9 rfl
  have swap11 : B.Cell (digits [2,0,3,4,2,1,3,5]) false 7574 := B.inv swap10 rfl
  have swap12 : B.Cell (digits [5,2,0,3,4,2,1,3]) false 7630 := charged B (digits [5]) swap11 rfl (by decide +kernel)
  have swap13 : B.Cell (digits [2,0,3,12,2,1,3,13]) false 1162 := B.inv swap6 rfl
  have swap14 : B.Cell (digits [13,2,0,3,12,2,1,3]) false 1228 := charged B (digits [13]) swap13 rfl (by decide +kernel)
  have swap15 : B.Cell (digits [12,4,13,5,2,0,3,4,2,1,3,12,5,13]) false 7818 := charged B (digits [12,4,13]) swap12 rfl (by decide +kernel)
  have swap16 : B.Cell (digits [12,4,13,2,0,3,12,2,1,3,5,13]) false 1350 := charged B (digits [12,4]) swap14 rfl (by decide +kernel)
  have swap17 : B.Cell (digits [12,4,13,5,2,0,3,4,12,2,1,3,5,13]) false 9168 := B.mul swap15 swap16 rfl
  have swap18 : B.Cell (digits [12,4,2,0,3,5,2,1,3,13]) false 7640 := charged B (digits [12]) swap10 rfl (by decide +kernel)
  have swap19 : B.Cell (digits [12,4,13,5,2,0,3,4,12,5,2,1,3,13]) false 16808 := B.mul swap17 swap18 rfl
  have swap20 : B.Cell (digits [12,4,13,5,2,0,3,4,12,5,13,2,1,3]) false 17970 := B.mul swap19 swap6 rfl
  have swap21 : B.Cell (digits [15,4,12,5,13]) false 637 := B.inv v84 rfl
  have swap22 : B.Cell (digits [12,4,13,5,14]) false 637 := B.inv swap21 rfl
  have swap23 : B.Cell (digits [14,12,4,13,5]) false 745 := charged B (digits [14]) swap22 rfl (by decide +kernel)
  have swap24 : B.Cell (digits [12,4,13,5,2,0,3,14,12,4,13,5,2,1,3,4,12,5,13]) false 1177 := charged B (digits [12,4,13,5,2,0,3]) swap23 rfl (by decide +kernel)
  have swap25 : B.Cell (digits [15,2,0,3,14,12,4,13,5,2,1,3,4,12,5,13]) false 1814 := B.mul swap21 swap24 rfl
  have swap26 : B.Cell (digits [15,2,0,3,14,2,1,3]) false 19784 := B.mul swap25 swap20 rfl
  have swap27 : B.Cell (digits [2,0,3,16,7,17]) false 1244 := B.inv v62 rfl
  have swap28 : B.Cell (digits [16,7,17,2,0,3]) false 1514 := charged B (digits [16,7,17]) swap27 rfl (by decide +kernel)
  have swap29 : B.Cell (digits [15,16,6,17,2,1,3,14]) false 1352 := charged B (digits [15]) v62 rfl (by decide +kernel)
  have swap30 : B.Cell (digits [16,4,6,17,2,1,3,14]) false 1731 := B.mul v68 swap29 rfl
  have swap31 : B.Cell (digits [15,2,0,3,16,5,17,15,2,1,3,14]) false 867 := charged B (digits [15,2,0,3]) v72 rfl (by decide +kernel)
  have swap32 : B.Cell (digits [16,4,6,5,17,15,2,1,3,14]) false 2598 := B.mul swap30 swap31 rfl
  have swap33 : B.Cell (digits [15,2,0,3,14,16,7,17,2,0,3,15,2,1,3,14]) false 1918 := charged B (digits [15,2,0,3,14]) swap28 rfl (by decide +kernel)
  have swap34 : B.Cell (digits [16,4,6,5,7,17,2,0,3,15,2,1,3,14]) false 4516 := B.mul swap32 swap33 rfl
  have swap35 : B.Cell (digits [16,4,6,5,7,17]) false 24300 := B.mul swap34 swap26 rfl
  have v116 : B.Cell (digits [4,6,5,7]) false 24368 := charged B (digits [17]) swap35 rfl (by decide +kernel)
  have v117 : B.Cell (digits [6,4,7,5]) false 24368 := B.inv v116 rfl
  have v118 : B.Cell (digits [5,6,4,7]) false 24424 := charged B (digits [5]) v117 rfl (by decide +kernel)
  have v119 : B.Cell (digits [21,5,6,4,7,20]) false 24480 := charged B (digits [21]) v118 rfl (by decide +kernel)
  have v120 : B.Cell (digits [21,5,2,6,3,4,7,20]) false 30822 := B.mul v67 v119 rfl
  have v121 : B.Cell (digits [20,8,21,7]) false 160 := by
    apply (good _ _).mpr
    change R 160 ((X 10) * ((X 4) * ((X 10)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c1
  have v122 : B.Cell (digits [6,20,9,21]) false 160 := B.inv v121 rfl
  have v123 : B.Cell (digits [21,6,20,9]) false 216 := charged B (digits [21]) v122 rfl (by decide +kernel)
  have v198 : B.Cell (digits [2,2,2]) false 301 := by
    apply (good _ _).mpr
    change R 301 ((X 1) * ((X 1) * ((X 1) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c10
  have v343 : B.Cell (digits [14,12,15,13]) false 232 := by
    apply (good _ _).mpr
    change R 232 ((X 7) * ((X 6) * ((X 7)⁻¹ * ((X 6)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c21
  have trailswitch0 : B.Cell (digits [12,2,5,3]) false 298 := B.inv v88 rfl
  have trailswitch1 : B.Cell (digits [2,4,3,13]) false 298 := B.inv trailswitch0 rfl
  have trailswitch2 : B.Cell (digits [13,2,4,3]) false 364 := charged B (digits [13]) trailswitch1 rfl (by decide +kernel)
  have trailswitch3 : B.Cell (digits [2,4,0,3,13,2,4,1,5,3]) false 608 := charged B (digits [2,4,0,3]) trailswitch2 rfl (by decide +kernel)
  have trailswitch4 : B.Cell (digits [12,2,0,3,13,2,4,1,5,3]) false 906 := B.mul trailswitch0 trailswitch3 rfl
  have trailswitch5 : B.Cell (digits [2,4,0,5,1,3]) false 256 := charged B (digits [2]) v35 rfl (by decide +kernel)
  have trailswitch6 : B.Cell (digits [12,2,0,3,13,2,1,3]) false 1162 := B.mul trailswitch4 trailswitch5 rfl
  have trailswitch7 : B.Cell (digits [2,0,3,12,2,1,3,13]) false 1162 := B.inv trailswitch6 rfl
  have trailswitch8 : B.Cell (digits [13,2,0,3,12,2,1,3]) false 1228 := charged B (digits [13]) trailswitch7 rfl (by decide +kernel)
  have trailswitch9 : B.Cell (digits [12,14,13,15]) false 232 := B.inv v343 rfl
  have trailswitch10 : B.Cell (digits [15,12,14,13]) false 340 := charged B (digits [15]) trailswitch9 rfl (by decide +kernel)
  have trailswitch11 : B.Cell (digits [13,15,12,14]) false 406 := charged B (digits [13]) trailswitch10 rfl (by decide +kernel)
  have trailswitch12 : B.Cell (digits [15,13,14,12]) false 406 := B.inv trailswitch11 rfl
  have trailswitch13 : B.Cell (digits [15,4,12,5,13]) false 637 := B.inv v84 rfl
  have trailswitch14 : B.Cell (digits [13,15,4,12,5]) false 703 := charged B (digits [13]) trailswitch13 rfl (by decide +kernel)
  have trailswitch15 : B.Cell (digits [15,13,4,12,5]) false 1109 := B.mul trailswitch12 trailswitch14 rfl
  have trailswitch16 : B.Cell (digits [3,3,3]) false 301 := B.inv v198 rfl
  have trailswitch17 : B.Cell (digits [3,3,3]) false 433 := charged B (digits [3,3]) trailswitch16 rfl (by decide +kernel)
  have trailswitch18 : B.Cell (digits [3,0,3,3,3,1,2]) false 555 := charged B (digits [3,0]) trailswitch17 rfl (by decide +kernel)
  have trailswitch19 : B.Cell (digits [2,2,0,3,3,3,1,2]) false 856 := B.mul v198 trailswitch18 rfl
  have trailswitch20 : B.Cell (digits [0,2,1,3]) false 3664 := B.inv v33 rfl
  have trailswitch21 : B.Cell (digits [3,0,2,1]) false 3730 := charged B (digits [3]) trailswitch20 rfl (by decide +kernel)
  have trailswitch22 : B.Cell (digits [2,2,0,3,3,1]) false 4586 := B.mul trailswitch19 trailswitch21 rfl
  have trailswitch23 : B.Cell (digits [0,4,1,5]) false 190 := B.inv v35 rfl
  have trailswitch24 : B.Cell (digits [5,0,4,1]) false 246 := charged B (digits [5]) trailswitch23 rfl (by decide +kernel)
  have trailswitch25 : B.Cell (digits [0,2,1,3]) false 3664 := B.inv v33 rfl
  have trailswitch26 : B.Cell (digits [0,2,2,1,3,3]) false 4586 := B.inv trailswitch22 rfl
  have trailswitch27 : B.Cell (digits [4,13,5,12,2,0,3,13,2,1,3,4,12,5]) false 1340 := charged B (digits [4,13,5]) trailswitch6 rfl (by decide +kernel)
  have trailswitch28 : B.Cell (digits [4,13,5,2,0,3,1,4,12,5]) false 3842 := charged B (digits [4,13,5]) v33 rfl (by decide +kernel)
  have trailswitch29 : B.Cell (digits [4,13,5,12,2,0,3,13,1,4,12,5]) false 5182 := B.mul trailswitch27 trailswitch28 rfl
  have trailswitch30 : B.Cell (digits [4,13,5,0,4,1,12,5]) false 368 := charged B (digits [4,13]) trailswitch24 rfl (by decide +kernel)
  have trailswitch31 : B.Cell (digits [4,13,5,12,2,0,3,13,4,1,12,5]) false 5550 := B.mul trailswitch29 trailswitch30 rfl
  have trailswitch32 : B.Cell (digits [4,13,0,2,1,3,12,5]) false 3786 := charged B (digits [4,13]) trailswitch25 rfl (by decide +kernel)
  have trailswitch33 : B.Cell (digits [4,13,5,12,2,0,3,13,4,2,1,3,12,5]) false 9336 := B.mul trailswitch31 trailswitch32 rfl
  have trailswitch34 : B.Cell (digits [4,13,2,0,3,12,2,1,3,5]) false 1284 := charged B (digits [4]) trailswitch8 rfl (by decide +kernel)
  have trailswitch35 : B.Cell (digits [4,13,5,12,2,0,3,13,4,12,2,1,3,5]) false 10620 := B.mul trailswitch33 trailswitch34 rfl
  have trailswitch36 : B.Cell (digits [4,2,0,3,1,5]) false 3720 := charged B (digits [4]) v33 rfl (by decide +kernel)
  have trailswitch37 : B.Cell (digits [4,13,5,12,2,0,3,13,4,12,1,5]) false 14340 := B.mul trailswitch35 trailswitch36 rfl
  have trailswitch38 : B.Cell (digits [4,13,5,12,2,0,3,13,4,12,5,1]) false 14530 := B.mul trailswitch37 v35 rfl
  have trailswitch39 : B.Cell (digits [4,13,5,12,2,0,3,13,4,12,5,2,2,1,3,3]) false 19116 := B.mul trailswitch38 trailswitch26 rfl
  have trailswitch40 : B.Cell (digits [4,13,5,12,14]) false 1109 := B.inv trailswitch15 rfl
  have trailswitch41 : B.Cell (digits [14,4,13,5,12]) false 1217 := charged B (digits [14]) trailswitch40 rfl (by decide +kernel)
  have trailswitch42 : B.Cell (digits [4,13,5,12,2,0,3,14,4,13,5,12,2,1,3,13,4,12,5]) false 1649 := charged B (digits [4,13,5,12,2,0,3]) trailswitch41 rfl (by decide +kernel)
  have trailswitch43 : B.Cell (digits [15,2,0,3,14,4,13,5,12,2,1,3,13,4,12,5]) false 2758 := B.mul trailswitch15 trailswitch42 rfl
  have trailswitch44 : B.Cell (digits [15,2,0,3,14,2,2,1,3,3]) false 21874 := B.mul trailswitch43 trailswitch39 rfl
  have trailswitch45 : B.Cell (digits [16,2,17,17,17]) false 357 := charged B (digits [16]) v52 rfl (by decide +kernel)
  have trailswitch46 : B.Cell (digits [16,2,17,3]) false 646 := B.mul trailswitch45 v51 rfl
  have trailswitch47 : B.Cell (digits [2,16,3,17]) false 646 := B.inv trailswitch46 rfl
  have trailswitch48 : B.Cell (digits [16,3,17,2]) false 848 := charged B (digits [16,3,17]) trailswitch47 rfl (by decide +kernel)
  have trailswitch49 : B.Cell (digits [2,0,3,16,7,17]) false 1244 := B.inv v62 rfl
  have trailswitch50 : B.Cell (digits [16,7,17,2,0,3]) false 1514 := charged B (digits [16,7,17]) trailswitch49 rfl (by decide +kernel)
  have trailswitch51 : B.Cell (digits [2,16,6,17,2,1,3,3]) false 1310 := charged B (digits [2]) v62 rfl (by decide +kernel)
  have trailswitch52 : B.Cell (digits [16,2,6,17,2,1,3,3]) false 1956 := B.mul trailswitch46 trailswitch51 rfl
  have trailswitch53 : B.Cell (digits [2,2,0,3,16,3,17,2,2,1,3,3]) false 1102 := charged B (digits [2,2,0,3]) trailswitch48 rfl (by decide +kernel)
  have trailswitch54 : B.Cell (digits [16,2,6,3,17,2,2,1,3,3]) false 3058 := B.mul trailswitch52 trailswitch53 rfl
  have trailswitch55 : B.Cell (digits [2,2,0,3,3,16,4,17,14,2,2,1,3,3]) false 699 := charged B (digits [2,2,0,3,3]) v68 rfl (by decide +kernel)
  have trailswitch56 : B.Cell (digits [16,2,6,3,4,17,14,2,2,1,3,3]) false 3757 := B.mul trailswitch54 trailswitch55 rfl
  have trailswitch57 : B.Cell (digits [2,2,0,3,3,15,16,7,17,2,0,3,14,2,2,1,3,3]) false 1942 := charged B (digits [2,2,0,3,3,15]) trailswitch50 rfl (by decide +kernel)
  have trailswitch58 : B.Cell (digits [16,2,6,3,4,7,17,2,0,3,14,2,2,1,3,3]) false 5699 := B.mul trailswitch56 trailswitch57 rfl
  have trailswitch59 : B.Cell (digits [2,2,0,3,3,15,2,1,3,16,5,17,15,2,0,3,14,2,2,1,3,3]) false 1187 := charged B (digits [2,2,0,3,3,15,2,1,3]) v72 rfl (by decide +kernel)
  have trailswitch60 : B.Cell (digits [16,2,6,3,4,7,5,17,15,2,0,3,14,2,2,1,3,3]) false 6886 := B.mul trailswitch58 trailswitch59 rfl
  have trailswitch61 : B.Cell (digits [2,2,0,3,3,15,2,1,3,14]) false 21874 := B.inv trailswitch44 rfl
  have trailswitch62 : B.Cell (digits [16,2,6,3,4,7,5,17]) false 28760 := B.mul trailswitch60 trailswitch61 rfl
  have trailswitch63 : B.Cell (digits [21,5,2,6,3,4,7,20]) false 28940 := charged B (digits [21,5,17]) trailswitch62 rfl (by decide +kernel)
  have v124 : B.Cell (digits [21,5,2,6,3,4,20,9]) false 29156 := B.mul trailswitch63 v123 rfl
  have v125 : B.Cell (digits [18,21,5,2,6,3,4,20,9,19]) false 29372 := charged B (digits [18]) v124 rfl (by decide +kernel)
  have v126 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,9,19]) false 30442 := B.mul v50 v125 rfl
  have v127 : B.Cell (digits [18,8,19,9]) false 402 := by
    apply (good _ _).mpr
    change R 402 ((X 9) * ((X 4) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c14
  have v128 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 30844 := B.mul v126 v127 rfl
  have v129 : B.Cell (digits []) false 0 := B.refl rfl
  have v130 : B.Cell (digits
        [18,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19]) false 4929 := charged B
        (digits [18]) v26 rfl (by decide +kernel)
  have v131 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,3,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 6275 := charged B (digits
        [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19]) v30 rfl (by decide +kernel)
  have v132 : B.Cell (digits
        [18,2,19,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 11204 := B.mul v130 v131 rfl
  have v133 : B.Cell (digits [32,32,32,18,32,19,33,33,33,33]) false 621 := charged B (digits
        [32,32,32]) v6 rfl (by decide +kernel)
  have v134 : B.Cell (digits [18,32,32,32,32,19,33,33,33,33]) false 2148 := B.mul v10 v133 rfl
  have v135 : B.Cell (digits [32,32,32,32,18,32,19,33,33,33,33,33]) false 677 := charged B (digits
        [32,32,32,32]) v6 rfl (by decide +kernel)
  have v136 : B.Cell (digits [18,32,32,32,32,32,19,33,33,33,33,33]) false 2825 := B.mul v134
        v135 rfl
  have v137 : B.Cell (digits [32,32,32,32,32,18,32,19,33,33,33,33,33,33]) false 733 := charged B
        (digits [32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v138 : B.Cell (digits [18,32,32,32,32,32,32,19,33,33,33,33,33,33]) false 3558 := B.mul
        v136 v137 rfl
  have v139 : B.Cell (digits [32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33]) false 789 :=
        charged B (digits [32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v140 : B.Cell (digits [18,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33]) false 4347 :=
        B.mul v138 v139 rfl
  have v141 : B.Cell (digits [32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33]) false 845
        := charged B (digits [32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v142 : B.Cell (digits [18,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33]) false 5192
        := B.mul v140 v141 rfl
  have v143 : B.Cell (digits [32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33])
        false 901 := charged B (digits [32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v144 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33])
        false 6093 := B.mul v142 v143 rfl
  have v145 : B.Cell (digits
        [32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,33]) false 957 := charged B
        (digits [32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v146 : B.Cell (digits
        [18,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,33]) false 7050 := B.mul
        v144 v145 rfl
  have v147 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 1013 := charged B (digits [32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v148 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 8063 := B.mul v146 v147 rfl
  have v149 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 1069 := charged B (digits [32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v150 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 9132 := B.mul v148 v149 rfl
  have v151 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 1125 := charged B (digits [32,32,32,32,32,32,32,32,32,32,32,32])
        v6 rfl (by decide +kernel)
  have v152 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 10257 := B.mul v150 v151 rfl
  have v153 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 1181 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v154 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 11438 := B.mul v152 v153 rfl
  have v155 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 1237 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v156 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 12675 := B.mul v154 v155 rfl
  have v157 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 1293 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v158 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 13968 := B.mul v156 v157 rfl
  have v159 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 1349 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v160 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 15317 := B.mul v158 v159 rfl
  have v161 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 1405 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v162 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 16722 := B.mul v160 v161 rfl
  have v163 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 1461 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v164 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 18183 := B.mul v162 v163
        rfl
  have v165 : B.Cell (digits [18,2,19,3]) false 29387 := B.mul v132 v164 rfl
  have v166 : B.Cell (digits [18,1,19,0]) false 3545 := charged B (digits [18,1,19]) v12 rfl (by decide +kernel)
  have v167 : B.Cell (digits [2,18,1,19,0,3]) false 3611 := charged B (digits [2]) v166 rfl (by decide +kernel)
  have v168 : B.Cell (digits [18,2,1,19,0,3]) false 32998 := B.mul v165 v167 rfl
  have v169 : B.Cell (digits [2,1,18,1,19,0,0,3]) false 3667 := charged B (digits [2,1]) v166 rfl (by decide +kernel)
  have v170 : B.Cell (digits [18,2,1,1,19,0,0,3]) false 36665 := B.mul v168 v169 rfl
  have v171 : B.Cell (digits [2,1,1,18,1,19,0,0,0,3]) false 3723 := charged B (digits [2,1,1]) v166 rfl (by decide +kernel)
  have v172 : B.Cell (digits [18,2,1,1,1,19,0,0,0,3]) false 40388 := B.mul v170 v171 rfl
  have v173 : B.Cell (digits [2,1,1,1,18,1,19,0,0,0,0,3]) false 3779 := charged B (digits [2,1,1,1])
        v166 rfl (by decide +kernel)
  have v174 : B.Cell (digits [18,2,1,1,1,1,19,0,0,0,0,3]) false 44167 := B.mul v172 v173 rfl
  have v175 : B.Cell (digits [2,1,1,1,1,18,1,19,0,0,0,0,0,3]) false 3835 := charged B (digits
        [2,1,1,1,1]) v166 rfl (by decide +kernel)
  have v176 : B.Cell (digits [18,2,1,1,1,1,1,19,0,0,0,0,0,3]) false 48002 := B.mul v174 v175 rfl
  have v177 : B.Cell (digits [2,1,1,1,1,1,18,1,19,0,0,0,0,0,0,3]) false 3891 := charged B (digits
        [2,1,1,1,1,1]) v166 rfl (by decide +kernel)
  have v178 : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 51893 := B.mul v176 v177 rfl
  have v179 : B.Cell (digits [2,1,1,1,1,1,1,18,0,0,0,0,0,0,3,19]) false 51893 := B.inv v178 rfl
  have v180 : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 52109 := charged B (digits
        [19]) v179 rfl (by decide +kernel)
  have v181 : B.Cell (digits [2,8,3,11]) false 241 := by
    apply (good _ _).mpr
    change R 241 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c4
  have v182 : B.Cell (digits [1,2,1,3,0,0]) false 3908 := charged B (digits [1]) v96 rfl (by decide +kernel)
  have v183 : B.Cell (digits [2,1,1,3,0,0]) false 7760 := B.mul v96 v182 rfl
  have v184 : B.Cell (digits [1,1,2,1,3,0,0,0]) false 3964 := charged B (digits [1,1]) v96 rfl (by decide +kernel)
  have v185 : B.Cell (digits [2,1,1,1,3,0,0,0]) false 11724 := B.mul v183 v184 rfl
  have v186 : B.Cell (digits [1,1,1,2,1,3,0,0,0,0]) false 4020 := charged B (digits [1,1,1]) v96 rfl (by decide +kernel)
  have v187 : B.Cell (digits [2,1,1,1,1,3,0,0,0,0]) false 15744 := B.mul v185 v186 rfl
  have v188 : B.Cell (digits [1,1,1,1,2,1,3,0,0,0,0,0]) false 4076 := charged B (digits [1,1,1,1])
        v96 rfl (by decide +kernel)
  have v189 : B.Cell (digits [2,1,1,1,1,1,3,0,0,0,0,0]) false 19820 := B.mul v187 v188 rfl
  have v190 : B.Cell (digits [1,1,1,1,1,2,1,3,0,0,0,0,0,0]) false 4132 := charged B (digits
        [1,1,1,1,1]) v96 rfl (by decide +kernel)
  have v191 : B.Cell (digits [2,1,1,1,1,1,1,3,0,0,0,0,0,0]) false 23952 := B.mul v189 v190 rfl
  have v192 : B.Cell (digits [1,1,1,1,1,1,2,0,0,0,0,0,0,3]) false 23952 := B.inv v191 rfl
  have v193 : B.Cell (digits [2,1,1,1,1,1,1,2,0,0,0,0,0,0,3,3]) false 24018 := charged B (digits
        [2]) v192 rfl (by decide +kernel)
  have v194 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,3,0,0,0,0,0,0]) false 24288
        := charged B (digits [1,1,1,1,1,1]) v192 rfl (by decide +kernel)
  have v195 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3]) false 48240
        := B.mul v194 v192 rfl
  have v196 : B.Cell (digits [2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 48372 := charged B (digits [2,2]) v195 rfl (by decide +kernel)
  have v197 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 72390 := B.mul v193 v196 rfl
  have v199 : B.Cell (digits [32,32,32,32,32,32,0,0,33,33,33,33,33,33,33,33,33,33,33,33]) false
        1162 := charged B (digits [32,32,32,32,32,32]) v20 rfl (by decide +kernel)
  have v200 : B.Cell (digits [0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33]) false 1988 := B.mul
        v20 v199 rfl
  have v201 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,0,0,0,0,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 2660 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32]) v200 rfl (by decide +kernel)
  have v202 : B.Cell (digits
        [0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33]) false 4648 := B.mul v200 v201 rfl
  have v203 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 1673 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32]) v1 rfl (by decide +kernel)
  have v204 : B.Cell (digits [0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33]) false 6321 := B.mul v202 v203 rfl
  have v205 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 7833 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32]) v204 rfl (by decide +kernel)
  have v206 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 14154 := B.mul v204 v205 rfl
  have v207 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33]) false 3353 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32]) v1 rfl (by decide +kernel)
  have v208 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 17507 := B.mul v206 v207 rfl
  have v209 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,2,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 5777 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v26 rfl (by decide +kernel)
  have v210 : B.Cell (digits
        [2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 10490 := B.mul v26 v209 rfl
  have v211 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,2,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 6841 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v26 rfl (by decide +kernel)
  have v212 : B.Cell (digits [2,2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 17331 := B.mul v210 v211
        rfl
  have v213 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3,3,3]) false 17331 := B.inv v212 rfl
  have v214 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 17632 := B.mul v213 v198 rfl
  have v215 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) false 35139 := B.mul v208
        v214 rfl
  have v216 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 35139 := B.inv v215 rfl
  have v217 : B.Cell (digits [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 35440 := B.mul
        v198 v216 rfl
  have v218 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 107830 :=
        B.mul v197 v217 rfl
  have v219 : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 24288 := charged B (digits
        [0,0,0,0,0,0]) v191 rfl (by decide +kernel)
  have v220 : B.Cell (digits [8,10,9,11]) false 210 := by
    apply (good _ _).mpr
    change R 210 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c6
  have v221 : B.Cell (digits [21,5,2,8,3,11,4,20]) false 353 := charged B (digits [21,5]) v181 rfl (by decide +kernel)
  have v222 : B.Cell (digits [5,10,4,27]) false 160 := by
    apply (good _ _).mpr
    change R 160 ((X 2)⁻¹ * ((X 5) * ((X 2) * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c26
  have v223 : B.Cell (digits [21,5,10,4,27,20]) false 216 := charged B (digits [21]) v222 rfl (by decide +kernel)
  have v224 : B.Cell (digits [21,5,2,8,3,4,27,20]) false 569 := B.mul v221 v223 rfl
  have v225 : B.Cell (digits [20,0,21,27]) false 186 := by
    apply (good _ _).mpr
    change R 186 ((X 10) * ((X 0) * ((X 10)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c2
  have v226 : B.Cell (digits [26,20,1,21]) false 186 := B.inv v225 rfl
  have v227 : B.Cell (digits [21,26,20,1]) false 242 := charged B (digits [21]) v226 rfl (by decide +kernel)
  have v228 : B.Cell (digits [21,5,2,8,3,4,20,1]) false 811 := B.mul v224 v227 rfl
  have v229 : B.Cell (digits [0,21,5,2,0,3,4,20,7,1]) false 4523 := charged B (digits [0]) v43 rfl (by decide +kernel)
  have v230 : B.Cell (digits [21,5,2,8,0,3,4,20,7,1]) false 5334 := B.mul v228 v229 rfl
  have v231 : B.Cell (digits [0,21,5,2,9,3,4,20]) false 811 := B.inv v228 rfl
  have v232 : B.Cell (digits [21,5,2,9,3,4,20,0]) false 1223 := charged B (digits [21,5,2,9,3,4,20])
        v231 rfl (by decide +kernel)
  have v233 : B.Cell (digits [0,6,21,5,2,9,3,4,20,0,7,1]) false 1413 := charged B (digits [0,6])
        v232 rfl (by decide +kernel)
  have v234 : B.Cell (digits [21,5,2,8,0,9,3,4,20,0,7,1]) false 6747 := B.mul v230 v233 rfl
  have v235 : B.Cell (digits [6,21,5,2,1,3,4,20]) false 4467 := B.inv v43 rfl
  have v236 : B.Cell (digits [21,5,2,1,3,4,20,6]) false 4879 := charged B (digits
        [21,5,2,1,3,4,20]) v235 rfl (by decide +kernel)
  have v237 : B.Cell (digits [0,6,1,21,5,2,1,3,4,20,6,0,7,1]) false 5125 := charged B (digits
        [0,6,1]) v236 rfl (by decide +kernel)
  have v238 : B.Cell (digits [21,5,2,8,0,9,1,3,4,20,6,0,7,1]) false 11872 := B.mul v234 v237 rfl
  have v239 : B.Cell (digits [0,6,1,7,21,5,2,0,8,1,9,3,4,20]) false 11872 := B.inv v238 rfl
  have v240 : B.Cell (digits [0,9,1,37]) false 298 := by
    apply (good _ _).mpr
    change R 298 ((X 0) * ((X 4)⁻¹ * ((X 0)⁻¹ * ((X 18)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c11
  have v241 : B.Cell (digits [22,9,37]) false 144 := by
    apply (good _ _).mpr
    change R 144 ((X 11) * ((X 4)⁻¹ * ((X 18)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c29
  have v242 : B.Cell (digits [36,8,23]) false 144 := B.inv v241 rfl
  have v243 : B.Cell (digits [0,9,1,8,23]) false 442 := B.mul v240 v242 rfl
  have v244 : B.Cell (digits [8,0,9,1,8,23,9]) false 498 := charged B (digits [8]) v243 rfl (by decide +kernel)
  have v245 : B.Cell (digits [22,9,23,8]) false 190 := by
    apply (good _ _).mpr
    change R 190 ((X 11) * ((X 4)⁻¹ * ((X 11)⁻¹ * ((X 4) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c12
  have v246 : B.Cell (digits [8,22,9,23]) false 246 := charged B (digits [8]) v245 rfl (by decide +kernel)
  have v247 : B.Cell (digits [8,0,9,1,23]) false 744 := B.mul v244 v246 rfl
  have v248 : B.Cell (digits [21,5,2,8,0,9,1,23,3,4,20]) false 922 := charged B (digits [21,5,2])
        v247 rfl (by decide +kernel)
  have v249 : B.Cell (digits [0,6,1,7,21,5,2,23,3,4,20]) false 12794 := B.mul v239 v248 rfl
  have v250 : B.Cell (digits [21,5,2,22,3,4,20,0,21,5,2,9,23,3,4,20]) false 1223 := charged B
        (digits [21,5,2,22,3,4,20]) v231 rfl (by decide +kernel)
  have v251 : B.Cell (digits [0,6,1,7,0,21,5,2,9,23,3,4,20]) false 14017 := B.mul v249 v250 rfl
  have v252 : B.Cell (digits [21,5,2,22,3,4,20,6,0,7,1]) false 12794 := B.inv v249 rfl
  have v253 : B.Cell (digits [6,0,7,1,21,5,2,22,3,4,20]) false 13174 := charged B (digits [6,0,7,1])
        v252 rfl (by decide +kernel)
  have v254 : B.Cell (digits [21,5,2,22,8,3,4,20,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 13642 :=
        charged B (digits [21,5,2,22,8,3,4,20]) v253 rfl (by decide +kernel)
  have v255 : B.Cell (digits [0,6,1,7,0,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 27659 := B.mul
        v251 v254 rfl
  have v256 : B.Cell (digits [1,21,5,2,8,3,4,20]) false 867 := charged B (digits [1]) v228 rfl (by decide +kernel)
  have v257 : B.Cell (digits [21,5,2,22,8,23,3,4,20,1,21,5,2,8,22,9,23,3,4,20]) false 1391 :=
        charged B (digits [21,5,2,22,8,23,3,4,20]) v256 rfl (by decide +kernel)
  have v258 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1,21,5,2,8,22,9,23,3,4,20]) false 29050 := B.mul
        v255 v257 rfl
  have v259 : B.Cell (digits [9,22,8,23]) false 190 := B.inv v245 rfl
  have v260 : B.Cell (digits [22,8,23,9]) false 246 := charged B (digits [8]) v259 rfl (by decide +kernel)
  have v261 : B.Cell (digits [21,5,2,22,8,23,9,3,4,20]) false 424 := charged B (digits [21,5,2])
        v260 rfl (by decide +kernel)
  have v262 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1]) false 29474 := B.mul v258 v261 rfl
  have v263 : B.Cell (digits [0,0,6,1,7,1,6,0,7,1]) false 29474 := B.inv v262 rfl
  have v264 : B.Cell (digits [6,0,7,0,6,1,7,1]) false 29854 := charged B (digits [6,0,7,1]) v263 rfl (by decide +kernel)
  have v265 : B.Cell (digits [21,5,2,22,3,4,20,6,21,5,2,1,23,3,4,20]) false 4879 := charged B
        (digits [21,5,2,22,3,4,20]) v235 rfl (by decide +kernel)
  have v266 : B.Cell (digits [0,6,1,21,5,2,1,23,3,4,20]) false 17673 := B.mul v249 v265 rfl
  have v267 : B.Cell (digits [21,5,2,22,0,3,4,20,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 13642 :=
        charged B (digits [21,5,2,22,0,3,4,20]) v253 rfl (by decide +kernel)
  have v268 : B.Cell (digits [0,6,1,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 31315 := B.mul v266
        v267 rfl
  have v269 : B.Cell (digits [7,21,5,2,0,3,4,20]) false 4601 := charged B (digits [7]) v43 rfl (by decide +kernel)
  have v270 : B.Cell (digits [21,5,2,22,0,23,3,4,20,7,21,5,2,0,22,1,23,3,4,20]) false 5125 :=
        charged B (digits [21,5,2,22,0,23,3,4,20]) v269 rfl (by decide +kernel)
  have v271 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,22,1,23,3,4,20]) false 36440 := B.mul
        v268 v270 rfl
  have v272 : B.Cell (digits [22,9,0,8,1]) false 442 := B.inv v243 rfl
  have v273 : B.Cell (digits [9,0,8,1,22]) false 666 := charged B (digits [9,0,8,1]) v272 rfl (by decide +kernel)
  have v274 : B.Cell (digits [22,0,9,0,8,1,22,1,23]) false 778 := charged B (digits [22,0]) v273 rfl (by decide +kernel)
  have v275 : B.Cell (digits [0,9,1,8,0,9,0,8,1,22,1,23]) false 1220 := B.mul v243 v274 rfl
  have v276 : B.Cell (digits [22,0,23,0,9,1,8,1,9,0,8,1]) false 1220 := B.inv v275 rfl
  have v277 : B.Cell (digits [3,4,20,6,21,1,5,2]) false 455 := charged B (digits [3,4]) v40 rfl (by decide +kernel)
  have v278 : B.Cell (digits [3,4,0,5,1,2]) false 256 := charged B (digits [3]) v35 rfl (by decide +kernel)
  have v279 : B.Cell (digits [3,4,20,6,21,5,1,2]) false 711 := B.mul v277 v278 rfl
  have v280 : B.Cell (digits [0,3,1,2]) false 3730 := charged B (digits [3]) v33 rfl (by decide +kernel)
  have v281 : B.Cell (digits [3,0,2,1]) false 3730 := B.inv v280 rfl
  have v282 : B.Cell (digits [3,4,20,6,21,5,2,1]) false 4441 := B.mul v279 v281 rfl
  have v283 : B.Cell (digits [0,3,4,20,7,21,5,2]) false 4441 := B.inv v282 rfl
  have v284 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,7,17,21,5,2]) false 4865 := charged B
        (digits [3,4,20,16,21,5,2]) v283 rfl (by decide +kernel)
  have v285 : B.Cell (digits [3,4,20,16,6,17,1,21,5,2]) false 5086 := charged B (digits [3,4,20])
        v63 rfl (by decide +kernel)
  have v286 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,1,21,5,2]) false 9951 := B.mul v284
        v285 rfl
  have v287 : B.Cell (digits [3,4,20,0,21,27,5,2]) false 308 := charged B (digits [3,4]) v225 rfl (by decide +kernel)
  have v288 : B.Cell (digits [26,5,11,4]) false 160 := B.inv v222 rfl
  have v289 : B.Cell (digits [3,4,26,5,11,2]) false 282 := charged B (digits [3,4]) v288 rfl (by decide +kernel)
  have v290 : B.Cell (digits [3,4,20,0,21,5,11,2]) false 590 := B.mul v287 v289 rfl
  have v291 : B.Cell (digits [10,2,9,3]) false 241 := B.inv v181 rfl
  have v292 : B.Cell (digits [3,10,2,9]) false 307 := charged B (digits [3]) v291 rfl (by decide +kernel)
  have v293 : B.Cell (digits [3,4,20,0,21,5,2,9]) false 897 := B.mul v290 v292 rfl
  have v294 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,21,5,2,9]) false 10848 := B.mul v286
        v293 rfl
  have v295 : B.Cell (digits [8,3,4,20,1,21,5,2]) false 897 := B.inv v293 rfl
  have v296 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,1,17,21,5,2]) false 1321 := charged B
        (digits [3,4,20,16,21,5,2]) v295 rfl (by decide +kernel)
  have v297 : B.Cell (digits [3,4,20,16,0,17,7,21,5,2]) false 518 := charged B (digits [3,4,20]) v57 rfl (by decide +kernel)
  have v298 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,7,21,5,2]) false 1839 := B.mul v296
        v297 rfl
  have v299 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,1]) false 6280 := B.mul v298
        v282 rfl
  have v300 : B.Cell (digits [0,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) false 6280 := B.inv v299 rfl
  have v301 : B.Cell (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,0]) false 7184 := charged B
        (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) v300 rfl (by decide +kernel)
  have v302 : B.Cell (digits [8,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,0,9]) false 7240 := charged B
        (digits [8]) v301 rfl (by decide +kernel)
  have v303 : B.Cell (digits [3,4,20,16,21,5,2,0,9,3,4,20,17,21,5,2,0,9]) false 18088 := B.mul
        v294 v302 rfl
  have v304 : B.Cell (digits [8,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) false 10848 := B.inv v294 rfl
  have v305 : B.Cell (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,8]) false 11752 := charged B
        (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) v304 rfl (by decide +kernel)
  have v306 : B.Cell (digits [8,1,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,8,0,9]) false 11864 :=
        charged B (digits [8,1]) v305 rfl (by decide +kernel)
  have v307 : B.Cell (digits [3,4,20,16,21,5,2,0,9,1,3,4,20,17,21,5,2,8,0,9]) false 29952 :=
        B.mul v303 v306 rfl
  have v308 : B.Cell (digits [8,1,9,3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,1,8,0,9]) false 6448 :=
        charged B (digits [8,1,9]) v299 rfl (by decide +kernel)
  have v309 : B.Cell (digits [3,4,20,16,21,5,2,0,9,1,8,3,4,20,17,21,5,2,1,8,0,9]) false 36400 :=
        B.mul v307 v308 rfl
  have v310 : B.Cell (digits [8,1,9,0,3,4,20,16,21,5,2,9,0,8,1,3,4,20,17,21,5,2]) false 36400 :=
        B.inv v309 rfl
  have v311 : B.Cell (digits [3,4,20,16,21,5,2,9,0,8,1,3,4,20,17,21,5,2,8,1,9,0]) false 37472 :=
        charged B (digits [3,4,20,16,21,5,2,9,0,8,1,3,4,20,17,21,5,2]) v310 rfl (by decide +kernel)
  have v312 : B.Cell (digits [8,1,9,3,4,20,16,21,5,2,9,0,8,1,3,4,20,17,21,5,2,8,1,9,0,8,0,9])
        false 37640 := charged B (digits [8,1,9]) v311 rfl (by decide +kernel)
  have v313 : B.Cell (digits [3,4,20,16,21,5,2,0,9,1,9,0,8,1,3,4,20,17,21,5,2,8,1,9,0,8,0,9])
        false 67592 := B.mul v307 v312 rfl
  have v314 : B.Cell (digits
        [8,1,9,1,8,0,9,3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,1,8,1,9,0,8,0,9]) false 6672 :=
        charged B (digits [8,1,9,1,8,0,9]) v299 rfl (by decide +kernel)
  have v315 : B.Cell (digits
        [3,4,20,16,21,5,2,0,9,1,9,0,8,1,8,3,4,20,17,21,5,2,1,8,1,9,0,8,0,9]) false 74264 :=
        B.mul v313 v314 rfl
  have v316 : B.Cell (digits
        [8,1,9,1,8,0,9,0,3,4,20,16,21,5,2,9,0,9,1,8,0,8,1,3,4,20,17,21,5,2]) false 74264 :=
        B.inv v315 rfl
  have v317 : B.Cell (digits [22,9,9,0,8,1,22,8,23]) false 778 := charged B (digits [22,9]) v273 rfl (by decide +kernel)
  have v318 : B.Cell (digits [0,9,1,9,0,8,1,22,8,23]) false 1220 := B.mul v243 v317 rfl
  have v319 : B.Cell (digits [0,9,1,9,0,8,1,8]) false 1410 := B.mul v318 v245 rfl
  have v320 : B.Cell (digits [3,4,20,16,21,5,2,0,9,1,9,0,8,1,8,3,4,20,17,21,5,2]) false 1834 :=
        charged B (digits [3,4,20,16,21,5,2]) v319 rfl (by decide +kernel)
  have v321 : B.Cell (digits [8,1,9,1,8,0,9,0]) false 76098 := B.mul v316 v320 rfl
  have v322 : B.Cell (digits [1,8,1,9,0,8,0,9]) false 76098 := B.inv v321 rfl
  have v323 : B.Cell (digits [9,0,8,0,9,1,8,1]) false 76266 := charged B (digits [0,9,0]) v322 rfl (by decide +kernel)
  have v324 : B.Cell (digits [0,9,0,8,1,9,1,8]) false 76266 := B.inv v323 rfl
  have v325 : B.Cell (digits [0,9,1,8,0,9,0,8,1,1]) false 76490 := charged B (digits [0,9,1,8])
        v324 rfl (by decide +kernel)
  have v326 : B.Cell (digits [22,0,23,1]) false 77710 := B.mul v276 v325 rfl
  have v327 : B.Cell (digits [21,5,2,22,0,23,1,3,4,20]) false 77888 := charged B (digits [21,5,2])
        v326 rfl (by decide +kernel)
  have trailnb0 : B.Cell (digits [16,21,5,2,0,3,4,20,7,17]) false 4535 := charged B (digits [16]) v43 rfl (by decide +kernel)
  have trailnb1 : B.Cell (digits [16,21,5,2,0,3,4,20,17,1]) false 9443 := B.mul trailnb0 v63 rfl
  have trailnb2 : B.Cell (digits [16,21,5,2,8,3,4,20,1,17]) false 879 := charged B (digits [16]) v228 rfl (by decide +kernel)
  have trailnb3 : B.Cell (digits [16,21,5,2,8,3,4,20,17,7]) false 1219 := B.mul trailnb2 v57 rfl
  have trailnb4 : B.Cell (digits [0,16,21,5,2,1,3,4,20,17]) false 9443 := B.inv trailnb1 rfl
  have trailnb5 : B.Cell (digits [16,21,5,2,1,3,4,20,17,0]) false 9991 := charged B (digits [16,21,5,2,1,3,4,20,17]) trailnb4 rfl (by decide +kernel)
  have trailnb6 : B.Cell (digits [6,16,21,5,2,9,3,4,20,17]) false 1219 := B.inv trailnb3 rfl
  have trailnb7 : B.Cell (digits [16,21,5,2,9,3,4,20,17,6]) false 1767 := charged B (digits [16,21,5,2,9,3,4,20,17]) trailnb6 rfl (by decide +kernel)
  have trailnb8 : B.Cell (digits [0,16,21,5,2,9,3,4,20,17,6,1]) false 1823 := charged B (digits [0]) trailnb7 rfl (by decide +kernel)
  have trailnb9 : B.Cell (digits [16,21,5,2,0,9,3,4,20,17,6,1]) false 11266 := B.mul trailnb1 trailnb8 rfl
  have trailnb10 : B.Cell (digits [0,7,16,21,5,2,1,3,4,20,17,0,6,1]) false 10181 := charged B (digits [0,7]) trailnb5 rfl (by decide +kernel)
  have trailnb11 : B.Cell (digits [16,21,5,2,0,9,1,3,4,20,17,0,6,1]) false 21447 := B.mul trailnb9 trailnb10 rfl
  have trailnb12 : B.Cell (digits [0,7,1,16,21,5,2,9,3,4,20,17,6,0,6,1]) false 2013 := charged B (digits [0,7,1]) trailnb7 rfl (by decide +kernel)
  have trailnb13 : B.Cell (digits [16,21,5,2,0,9,1,9,3,4,20,17,6,0,6,1]) false 23460 := B.mul trailnb11 trailnb12 rfl
  have trailnb14 : B.Cell (digits [0,7,1,7,16,21,5,2,0,3,4,20,17,1,6,0,6,1]) false 9823 := charged B (digits [0,7,1,7]) trailnb1 rfl (by decide +kernel)
  have trailnb15 : B.Cell (digits [16,21,5,2,0,9,1,9,0,3,4,20,17,1,6,0,6,1]) false 33283 := B.mul trailnb13 trailnb14 rfl
  have trailnb16 : B.Cell (digits [0,7,1,7,0,16,21,5,2,8,3,4,20,17,7,1,6,0,6,1]) false 1655 := charged B (digits [0,7,1,7,0]) trailnb3 rfl (by decide +kernel)
  have trailnb17 : B.Cell (digits [16,21,5,2,0,9,1,9,0,8,3,4,20,17,7,1,6,0,6,1]) false 34938 := B.mul trailnb15 trailnb16 rfl
  have trailnb18 : B.Cell (digits [0,7,1,7,0,6,16,21,5,2,1,3,4,20,17,0,7,1,6,0,6,1]) false 10561 := charged B (digits [0,7,1,7,0,6]) trailnb5 rfl (by decide +kernel)
  have trailnb19 : B.Cell (digits [16,21,5,2,0,9,1,9,0,8,1,3,4,20,17,0,7,1,6,0,6,1]) false 45499 := B.mul trailnb17 trailnb18 rfl
  have trailnb20 : B.Cell (digits [0,7,1,7,0,6,1,16,21,5,2,8,3,4,20,17,7,0,7,1,6,0,6,1]) false 1845 := charged B (digits [0,7,1,7,0,6,1]) trailnb3 rfl (by decide +kernel)
  have trailnb21 : B.Cell (digits [16,21,5,2,0,9,1,9,0,8,1,8,3,4,20,17,7,0,7,1,6,0,6,1]) false 47344 := B.mul trailnb19 trailnb20 rfl
  have trailnb22 : B.Cell (digits [0,7,1,7,0,6,1,6,16,21,5,2,9,0,9,1,8,0,8,1,3,4,20,17]) false 47344 := B.inv trailnb21 rfl
  have trailnb23 : B.Cell (digits [16,21,5,2,0,9,1,9,0,8,1,8,3,4,20,17]) false 1656 := charged B (digits [16,21,5,2]) v319 rfl (by decide +kernel)
  have trailnb24 : B.Cell (digits [0,7,1,7,0,6,1,6]) false 49000 := B.mul trailnb22 trailnb23 rfl
  have v328 : B.Cell (digits [0,6,1,6,0,7,1,7]) false 49380 := charged B (digits [6,0,6,1]) trailnb24 rfl (by decide +kernel)
  have v329 : B.Cell (digits [14,16,4,17]) false 571 := B.inv v72 rfl
  have v330 : B.Cell (digits [16,14,16,4,17,17]) false 639 := charged B (digits [16]) v329 rfl (by decide +kernel)
  have v331 : B.Cell (digits [2,5,17,17,2,4,3]) false 547 := charged B (digits [2,5]) v53 rfl (by decide +kernel)
  have v332 : B.Cell (digits [16,16,5,17,17,2,4,3]) false 836 := B.mul v51 v331 rfl
  have v333 : B.Cell (digits [16,14,17,2,4,3]) false 1475 := B.mul v330 v332 rfl
  have v334 : B.Cell (digits [16,14,17,12]) false 1961 := B.mul v333 v92 rfl
  have v335 : B.Cell (digits [15,16,14,17,12,14]) false 2069 := charged B (digits [15]) v334 rfl (by decide +kernel)
  have v336 : B.Cell (digits [16,4,14,17,12,14]) false 2448 := B.mul v68 v335 rfl
  have v337 : B.Cell (digits [15,13,16,5,17,15,12,14]) false 745 := charged B (digits [15,13]) v72 rfl (by decide +kernel)
  have v338 : B.Cell (digits [16,4,14,5,17,15,12,14]) false 3193 := B.mul v336 v337 rfl
  have v339 : B.Cell (digits [13,16,15,17]) false 1961 := B.inv v334 rfl
  have v340 : B.Cell (digits [16,15,17,13]) false 2205 := charged B (digits [16,15,17]) v339 rfl (by decide +kernel)
  have v341 : B.Cell (digits [15,13,14,16,15,17,13,15,12,14]) false 2487 := charged B (digits
        [15,13,14]) v340 rfl (by decide +kernel)
  have v342 : B.Cell (digits [16,4,14,5,15,17,13,15,12,14]) false 5680 := B.mul v338 v341 rfl
  have v344 : B.Cell (digits [15,13,14,12]) false 406 := charged B (digits [15,13]) v343 rfl (by decide +kernel)
  have v345 : B.Cell (digits [16,4,14,5,15,17]) false 6086 := B.mul v342 v344 rfl
  have v346 : B.Cell (digits [4,14,5,15]) false 6154 := charged B (digits [17]) v345 rfl (by decide +kernel)
  have v347 : B.Cell (digits [15,4,14,5]) false 6262 := charged B (digits [15]) v346 rfl (by decide +kernel)
  have v348 : B.Cell (digits [16,12,2,5,3,17]) false 366 := charged B (digits [16]) v91 rfl (by decide +kernel)
  have v349 : B.Cell (digits [16,2,17,17,17]) false 357 := charged B (digits [16]) v52 rfl (by decide +kernel)
  have v350 : B.Cell (digits [16,2,17,3]) false 646 := B.mul v349 v51 rfl
  have v351 : B.Cell (digits [2,16,3,17]) false 646 := B.inv v350 rfl
  have v352 : B.Cell (digits [3,17,2,16]) false 780 := charged B (digits [3,17]) v351 rfl (by decide +kernel)
  have v353 : B.Cell (digits [2,16,4,3,17,2,16,5,17,3]) false 970 := charged B (digits [2,16,4])
        v352 rfl (by decide +kernel)
  have v354 : B.Cell (digits [16,2,4,3,17,2,16,5,17,3]) false 1616 := B.mul v350 v353 rfl
  have v355 : B.Cell (digits [16,12,17,2,16,5,17,3]) false 1982 := B.mul v348 v354 rfl
  have v356 : B.Cell (digits [2,16,4,17,14,3]) false 445 := charged B (digits [2]) v68 rfl (by decide +kernel)
  have v357 : B.Cell (digits [16,12,17,2,14,3]) false 2427 := B.mul v355 v356 rfl
  have v358 : B.Cell (digits [15,16,12,17,2,14,3,14]) false 2535 := charged B (digits [15]) v357 rfl (by decide +kernel)
  have v359 : B.Cell (digits [16,4,12,17,2,14,3,14]) false 2914 := B.mul v68 v358 rfl
  have v360 : B.Cell (digits [15,2,15,3,16,5,17,15,2,14,3,14]) false 919 := charged B (digits
        [15,2,15,3]) v72 rfl (by decide +kernel)
  have v361 : B.Cell (digits [16,4,12,5,17,15,2,14,3,14]) false 3833 := B.mul v359 v360 rfl
  have v362 : B.Cell (digits [2,15,3,16,13,17]) false 2427 := B.inv v357 rfl
  have v363 : B.Cell (digits [16,13,17,2,15,3]) false 2629 := charged B (digits [16,13,17]) v362 rfl (by decide +kernel)
  have v364 : B.Cell (digits [15,2,15,3,14,16,13,17,2,15,3,15,2,14,3,14]) false 3085 := charged B
        (digits [15,2,15,3,14]) v363 rfl (by decide +kernel)
  have v365 : B.Cell (digits [16,4,12,5,13,17,2,15,3,15,2,14,3,14]) false 6918 := B.mul v361
        v364 rfl
  have v366 : B.Cell (digits [15,2,15,3,14,2,14,3,16,12,4,13,5,17]) false 6918 := B.inv v365 rfl
  have v367 : B.Cell (digits [16,4,12,5,13,15,17]) false 461 := charged B (digits [16]) v82 rfl (by decide +kernel)
  have v368 : B.Cell (digits [15,2,15,3,14,2,14,3,16,15,17]) false 7379 := B.mul v366 v367 rfl
  have v369 : B.Cell (digits [15,2,15,3,14,2,14,3,12]) false 9340 := B.mul v368 v334 rfl
  have v370 : B.Cell (digits [2,15,3,14,2,14,3,12,15]) false 9448 := charged B (digits [14]) v369 rfl (by decide +kernel)
  have v371 : B.Cell (digits [14,2,14,3,12,15,2,15,3]) false 9688 := charged B (digits [2,14,3])
        v370 rfl (by decide +kernel)
  have v372 : B.Cell (digits [13,16,12,17,2,14,3,12]) false 2493 := charged B (digits [13]) v357 rfl (by decide +kernel)
  have v373 : B.Cell (digits [16,14,12,17,2,14,3,12]) false 4454 := B.mul v334 v372 rfl
  have v374 : B.Cell (digits [13,2,15,3,16,15,17,13,2,14,3,12]) false 2511 := charged B (digits
        [13,2,15,3]) v340 rfl (by decide +kernel)
  have v375 : B.Cell (digits [16,14,12,15,17,13,2,14,3,12]) false 6965 := B.mul v373 v374 rfl
  have v376 : B.Cell (digits [13,2,15,3,12,16,13,17,2,15,3,13,2,14,3,12]) false 3001 := charged B
        (digits [13,2,15,3,12]) v363 rfl (by decide +kernel)
  have v377 : B.Cell (digits [16,14,12,15,13,17,2,15,3,13,2,14,3,12]) false 9966 := B.mul v375
        v376 rfl
  have v378 : B.Cell (digits [13,2,15,3,12,2,14,3,16,12,14,13,15,17]) false 9966 := B.inv v377 rfl
  have v379 : B.Cell (digits [16,14,12,15,13,17]) false 300 := charged B (digits [16]) v343 rfl (by decide +kernel)
  have v380 : B.Cell (digits [13,2,15,3,12,2,14,3]) false 10266 := B.mul v378 v379 rfl
  have v381 : B.Cell (digits [2,15,3,13,2,14,3,12]) false 10266 := B.inv v380 rfl
  have v382 : B.Cell (digits [2,14,3,12,2,15,3,13]) false 10572 := charged B (digits [2,14,3,12])
        v381 rfl (by decide +kernel)
  have v383 : B.Cell (digits [12,2,14,3,13,2,15,3]) false 10572 := B.inv v382 rfl
  have v384 : B.Cell (digits [2,14,3,13,2,15,3,12]) false 11118 := charged B (digits
        [2,14,3,13,2,15,3]) v383 rfl (by decide +kernel)
  have v385 : B.Cell (digits [2,14,3,14,13,2,15,3,12,2,14,3,15,2,15,3]) false 11706 := charged B
        (digits [2,14,3,14,2,15,3]) v384 rfl (by decide +kernel)
  have v386 : B.Cell (digits [14,12,2,14,3,15,2,15,3]) false 21394 := B.mul v371 v385 rfl
  have v387 : B.Cell (digits [2,14,3,14,2,15,3,13,15]) false 21394 := B.inv v386 rfl
  have v388 : B.Cell (digits [2,14,3,14,2,15,3,39]) false 21607 := B.mul v387 v80 rfl
  have v389 : B.Cell (digits [12,14,13,15]) false 232 := B.inv v343 rfl
  have v390 : B.Cell (digits [4,8,5,9]) false 198 := by
    apply (good _ _).mpr
    change R 198 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c22
  have v391 : B.Cell (digits [12,8,13,9]) false 241 := by
    apply (good _ _).mpr
    change R 241 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c23
  have v392 : B.Cell (digits [8,18,9,19]) false 402 := B.inv v127 rfl
  have v393 : B.Cell (digits [19,8,18,9]) false 618 := charged B (digits [19]) v392 rfl (by decide +kernel)
  have v394 : B.Cell (digits [18,21,5,2,19,8,18,9,3,4,20,19]) false 1012 := charged B (digits
        [18,21,5,2]) v393 rfl (by decide +kernel)
  have v395 : B.Cell (digits [18,21,5,2,8,3,4,20,1,19]) false 1027 := charged B (digits [18]) v228 rfl (by decide +kernel)
  have v396 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,1,19]) false 2039 := B.mul v394 v395 rfl
  have v397 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,19,1]) false 5096 := B.mul v396 v11 rfl
  have v398 : B.Cell (digits [0,18,21,5,2,19,0,18,3,4,20,19,7,1]) false 8866 := charged B (digits
        [0]) v47 rfl (by decide +kernel)
  have v399 : B.Cell (digits [18,21,5,2,19,8,0,18,3,4,20,19,7,1]) false 13962 := B.mul v397 v398 rfl
  have v400 : B.Cell (digits [0,18,21,5,2,19,9,18,3,4,20,19]) false 5096 := B.inv v397 rfl
  have v401 : B.Cell (digits [18,21,5,2,19,9,18,3,4,20,19,0]) false 6372 := charged B (digits
        [18,21,5,2,19,9,18,3,4,20,19]) v400 rfl (by decide +kernel)
  have v402 : B.Cell (digits [0,6,18,21,5,2,19,9,18,3,4,20,19,0,7,1]) false 6562 := charged B
        (digits [0,6]) v401 rfl (by decide +kernel)
  have v403 : B.Cell (digits [18,21,5,2,19,8,0,9,18,3,4,20,19,0,7,1]) false 20524 := B.mul v399
        v402 rfl
  have v404 : B.Cell (digits [6,18,21,5,2,19,1,18,3,4,20,19]) false 8810 := B.inv v47 rfl
  have v405 : B.Cell (digits [18,21,5,2,19,1,18,3,4,20,19,6]) false 10086 := charged B (digits
        [18,21,5,2,19,1,18,3,4,20,19]) v404 rfl (by decide +kernel)
  have v406 : B.Cell (digits [0,6,1,18,21,5,2,19,1,18,3,4,20,19,6,0,7,1]) false 10332 := charged B
        (digits [0,6,1]) v405 rfl (by decide +kernel)
  have v407 : B.Cell (digits [18,21,5,2,19,8,0,9,1,18,3,4,20,19,6,0,7,1]) false 30856 := B.mul
        v403 v406 rfl
  have v408 : B.Cell (digits [0,6,1,7,18,21,5,2,19,0,8,1,9,18,3,4,20,19]) false 30856 := B.inv
        v407 rfl
  have v409 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,0,8,1,9]) false 31466 := charged B
        (digits [18,3,4,20,19]) v408 rfl (by decide +kernel)
  have v410 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 32210 := B.mul v409
        v247 rfl
  have v411 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,0,8,1,9]) false 12050 := charged B (digits
        [3,4,20]) v239 rfl (by decide +kernel)
  have v412 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 12794 := B.mul v411 v247 rfl
  have v413 : B.Cell (digits [4,26,5,11]) false 216 := charged B (digits [4]) v288 rfl (by decide +kernel)
  have v414 : B.Cell (digits [6,4,26,5,11,7]) false 350 := charged B (digits [6]) v413 rfl (by decide +kernel)
  have v415 : B.Cell (digits [4,6,26,5,11,7]) false 24718 := B.mul v116 v414 rfl
  have v416 : B.Cell (digits [4,7,5,6]) false 24614 := charged B (digits [4,7,5]) v117 rfl (by decide +kernel)
  have v417 : B.Cell (digits [6,10,4,7,5,6,11,7]) false 24804 := charged B (digits [6,10]) v416 rfl (by decide +kernel)
  have v418 : B.Cell (digits [4,6,26,7,5,6,11,7]) false 49522 := B.mul v415 v417 rfl
  have v419 : B.Cell (digits [10,4,27,5]) false 216 := B.inv v413 rfl
  have v420 : B.Cell (digits [4,27,5,10]) false 462 := charged B (digits [4,27,5]) v419 rfl (by decide +kernel)
  have v421 : B.Cell (digits [6,10,7,4,27,5,10,6,11,7]) false 786 := charged B (digits [6,10,7])
        v420 rfl (by decide +kernel)
  have v422 : B.Cell (digits [4,6,26,7,27,5,10,6,11,7]) false 50308 := B.mul v418 v421 rfl
  have v423 : B.Cell (digits [6,10,7,11,4,26,6,27,7,5]) false 50308 := B.inv v422 rfl
  have v424 : B.Cell (digits [6,20,0,21,27,7]) false 320 := charged B (digits [6]) v225 rfl (by decide +kernel)
  have v425 : B.Cell (digits [20,8,0,21,27,7]) false 480 := B.mul v121 v424 rfl
  have v426 : B.Cell (digits [20,9,21,6]) false 328 := charged B (digits [20,9,21]) v122 rfl (by decide +kernel)
  have v427 : B.Cell (digits [6,26,20,9,21,6,27,7]) false 596 := charged B (digits [6,26]) v426 rfl (by decide +kernel)
  have v428 : B.Cell (digits [20,8,0,9,21,6,27,7]) false 1076 := B.mul v425 v427 rfl
  have v429 : B.Cell (digits [20,1,21,26]) false 354 := charged B (digits [20,1,21]) v226 rfl (by decide +kernel)
  have v430 : B.Cell (digits [6,26,7,20,1,21,26,6,27,7]) false 756 := charged B (digits [6,26,7])
        v429 rfl (by decide +kernel)
  have v431 : B.Cell (digits [20,8,0,9,1,21,26,6,27,7]) false 1832 := B.mul v428 v430 rfl
  have v432 : B.Cell (digits [6,26,7,27,20,0,8,1,9,21]) false 1832 := B.inv v431 rfl
  have v433 : B.Cell (digits [20,8,0,9,1,23,21]) false 800 := charged B (digits [20]) v247 rfl (by decide +kernel)
  have v434 : B.Cell (digits [6,26,7,27,20,23,21]) false 2632 := B.mul v432 v433 rfl
  have v435 : B.Cell (digits [20,22,21,25]) false 145 := by
    apply (good _ _).mpr
    change R 145 ((X 10) * ((X 11) * ((X 10)⁻¹ * ((X 12)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c15
  have v436 : B.Cell (digits [6,26,7,27,25]) false 2777 := B.mul v434 v435 rfl
  have v437 : B.Cell (digits [4,6,26,7,27,25,5]) false 2833 := charged B (digits [4]) v436 rfl (by decide +kernel)
  have v438 : B.Cell (digits [6,10,7,11,4,25,5]) false 53141 := B.mul v423 v437 rfl
  have v439 : B.Cell (digits [22,0,8,1,9]) false 744 := B.inv v247 rfl
  have v440 : B.Cell (digits [4,22,0,8,1,9,5]) false 800 := charged B (digits [4]) v439 rfl (by decide +kernel)
  have v441 : B.Cell (digits [8,4,0,5,1,9]) false 246 := charged B (digits [8]) v35 rfl (by decide +kernel)
  have v442 : B.Cell (digits [4,8,0,5,1,9]) false 444 := B.mul v390 v441 rfl
  have v443 : B.Cell (digits [8,4,9,5]) false 198 := B.inv v390 rfl
  have v444 : B.Cell (digits [4,9,5,8]) false 366 := charged B (digits [4,9,5]) v443 rfl (by decide +kernel)
  have v445 : B.Cell (digits [8,0,4,9,5,8,1,9]) false 478 := charged B (digits [8,0]) v444 rfl (by decide +kernel)
  have v446 : B.Cell (digits [4,8,0,9,5,8,1,9]) false 922 := B.mul v442 v445 rfl
  have v447 : B.Cell (digits [4,1,5,0]) false 358 := charged B (digits [4,1,5]) v36 rfl (by decide +kernel)
  have v448 : B.Cell (digits [8,0,9,4,1,5,0,8,1,9]) false 526 := charged B (digits [8,0,9]) v447 rfl (by decide +kernel)
  have v449 : B.Cell (digits [4,8,0,9,1,5,0,8,1,9]) false 1448 := B.mul v446 v448 rfl
  have v450 : B.Cell (digits [4,22,5,0,8,1,9]) false 2248 := B.mul v440 v449 rfl
  have v451 : B.Cell (digits [4,22,5,23]) false 2992 := B.mul v450 v247 rfl
  have v452 : B.Cell (digits [22,4,23,5]) false 2992 := B.inv v451 rfl
  have v453 : B.Cell (digits [23,4,22,5]) false 3048 := charged B (digits [23]) v451 rfl (by decide +kernel)
  have v454 : B.Cell (digits [4,22,24,5,23,4,22,25,23,5]) false 3350 := charged B (digits
        [4,22,24,5]) v453 rfl (by decide +kernel)
  have v455 : B.Cell (digits [22,4,24,5,23,4,22,25,23,5]) false 6342 := B.mul v452 v454 rfl
  have v456 : B.Cell (digits [23,25,11,29]) false 235 := by
    apply (good _ _).mpr
    change R 235 ((X 11)⁻¹ * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 14)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c24
  have v457 : B.Cell (digits [28,22,24]) false 162 := by
    apply (good _ _).mpr
    change R 162 ((X 14) * ((X 11) * ((X 12) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c25
  have v458 : B.Cell (digits [23,25,11,22,24]) false 397 := B.mul v456 v457 rfl
  have v459 : B.Cell (digits [22,24,23,25,11]) false 587 := charged B (digits [22,24]) v458 rfl (by decide +kernel)
  have v460 : B.Cell (digits [4,22,24,23,25,11,5]) false 643 := charged B (digits [4]) v459 rfl (by decide +kernel)
  have v461 : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 6985 := B.mul v455 v460 rfl
  have v462 : B.Cell (digits [5,11,4,26]) false 328 := charged B (digits [5,11,4]) v288 rfl (by decide +kernel)
  have v463 : B.Cell (digits [26,18,5,11,4,26,19,27]) false 678 := charged B (digits [26,18]) v462 rfl (by decide +kernel)
  have v464 : B.Cell (digits [5,10,4,18,5,11,4,26,19,27]) false 838 := B.mul v222 v463 rfl
  have v465 : B.Cell (digits [26,18,27,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false 1538 :=
        charged B (digits [26,18,27,19]) v464 rfl (by decide +kernel)
  have v466 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false
        2376 := B.mul v464 v465 rfl
  have v467 : B.Cell (digits [26,18,27,31]) false 274 := by
    apply (good _ _).mpr
    change R 274 ((X 13) * ((X 9) * ((X 13)⁻¹ * ((X 15)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c27
  have v468 : B.Cell (digits [30,19,26,18,27,31,18,31]) false 556 := charged B (digits [30,19]) v467 rfl (by decide +kernel)
  have v469 : B.Cell (digits [26,18,27,19,26,18,27,31,18,31]) false 830 := B.mul v467 v468 rfl
  have v470 : B.Cell (digits [30,19,30,19]) true 668 := by
    apply (odd _ _).mpr
    change R 668 ((X 15) * ((X 9)⁻¹ * ((X 15) * ((X 9)⁻¹ * (1))))) j
    simpa only [mul_assoc, mul_one] using h.c28
  have v471 : B.Cell (digits [26,18,27,19,26,18,27,19]) true 1498 := B.mul v469 v470 rfl
  have v472 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,19]) true 3874 := B.mul v466
        v471 rfl
  have v473 : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 3930 := charged B
        (digits [4]) v472 rfl (by decide +kernel)
  have v474 : B.Cell (digits [4,18,5,10,4,19,5,11,4,18,5,10,4,19,5,11]) true 3930 := B.inv v473 rfl
  have v475 : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 4370 := charged B
        (digits [10,4,19,5,11]) v474 rfl (by decide +kernel)
  have v476 : B.Cell (digits [15,4,12,5,13]) false 501 := charged B (digits [15]) v82 rfl (by decide +kernel)
  have v477 : B.Cell (digits [38,15,13]) false 445 := B.mul v81 v343 rfl
  have v478 : B.Cell (digits [12,14,39]) false 445 := B.inv v477 rfl
  have v479 : B.Cell (digits [18,3,4,20,3,4,20,0,19,1,18,21,5,2,21,5,2,19]) false 3845 := charged B
        (digits [18,3,4,20,3,4,20,19]) v11 rfl (by decide +kernel)
  have v480 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,19,9]) false 5706 := charged B (digits
        [18,3,4,20,19]) v400 rfl (by decide +kernel)
  have v481 : B.Cell (digits [8,18,21,5,2,19,7,18,3,4,20,19]) false 30844 := B.inv v128 rfl
  have v482 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,21,5,2,19,7,18,3,4,20,19]) false 36550
        := B.mul v480 v481 rfl
  have v483 : B.Cell (digits [18,3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,19,7]) false 37160 :=
        charged B (digits [18,3,4,20,19]) v482 rfl (by decide +kernel)
  have trailseam0 : B.Cell (digits [3,4,20,3,4,20,0,21,5,2,9,21,5,2]) false 1075 := charged B (digits [3,4,20]) v293 rfl (by decide +kernel)
  have trailseam1 : B.Cell (digits [8,21,5,2,7,3,4,20]) false 29156 := B.inv v124 rfl
  have trailseam2 : B.Cell (digits [3,4,20,8,21,5,2,7]) false 29334 := charged B (digits [3,4,20]) trailseam1 rfl (by decide +kernel)
  have trailseam3 : B.Cell (digits [3,4,20,3,4,20,0,21,5,2,21,5,2,7]) false 30409 := B.mul trailseam0 trailseam2 rfl
  have trailseam4 : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,7,19]) false 30625 := charged B (digits [18]) trailseam3 rfl (by decide +kernel)
  have v484 : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 31085 := B.mul trailseam4 v46 rfl
  have v485 : B.Cell (digits [3,4,20,3,4,20,19,0,18,1,21,5,2,21,5,2]) false 3629 := charged B
        (digits [3,4,20,3,4,20]) v13 rfl (by decide +kernel)
  have v486 : B.Cell (digits [8,21,5,2,7,3,4,20]) false 29156 := B.inv v124 rfl
  have v487 : B.Cell (digits [3,4,20,0,21,5,2,21,5,2,7,3,4,20]) false 30053 := B.mul v293 v486 rfl
  have v488 : B.Cell (digits [3,4,20,3,4,20,0,21,5,2,21,5,2,7]) false 30231 := charged B (digits
        [3,4,20]) v487 rfl (by decide +kernel)
  have v489 : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 33860 := B.mul v485
        v488 rfl
  have v490 : B.Cell (digits [18,3,4,20,3,4,20,6,19,7,18,21,5,2,21,5,2,19]) false 1248 := charged B
        (digits [18,3,4,20,3,4,20,19]) v46 rfl (by decide +kernel)
  have v491 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,19,1]) false 9420 := charged B (digits
        [18,3,4,20,19]) v404 rfl (by decide +kernel)
  have v492 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,21,5,2,19,9,18,3,4,20,19]) false 14516 :=
        B.mul v491 v400 rfl
  have v493 : B.Cell (digits [18,3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,19,9]) false 15126 := charged B
        (digits [18,3,4,20,19]) v492 rfl (by decide +kernel)
  have v494 : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 16374 := B.mul v490
        v493 rfl
  have v495 : B.Cell (digits [3,4,20,3,4,20,19,6,18,7,21,5,2,21,5,2]) false 1032 := charged B (digits
        [3,4,20,3,4,20]) v49 rfl (by decide +kernel)
  have v496 : B.Cell (digits [3,4,20,6,21,5,2,21,5,2,9,3,4,20]) false 5252 := B.mul v282 v231 rfl
  have v497 : B.Cell (digits [3,4,20,3,4,20,6,21,5,2,21,5,2,9]) false 5430 := charged B (digits
        [3,4,20]) v496 rfl (by decide +kernel)
  have v498 : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 6462 := B.mul v495
        v497 rfl
  have v499 : B.Cell (digits [0,18,6,19,7,1]) false 516 := charged B (digits [0]) v46 rfl (by decide +kernel)
  have v500 : B.Cell (digits [18,0,6,19,7,1]) false 3573 := B.mul v11 v499 rfl
  have v501 : B.Cell (digits [0,6,18,1,19,0,7,1]) false 3735 := charged B (digits [0,6]) v166 rfl (by decide +kernel)
  have v502 : B.Cell (digits [18,0,6,1,19,0,7,1]) false 7308 := B.mul v500 v501 rfl
  have v503 : B.Cell (digits [18,7,19,6]) false 1026 := charged B (digits [18,7,19]) v48 rfl (by decide +kernel)
  have v504 : B.Cell (digits [0,6,1,18,7,19,6,0,7,1]) false 1272 := charged B (digits [0,6,1]) v503 rfl (by decide +kernel)
  have v505 : B.Cell (digits [18,0,6,1,7,19,6,0,7,1]) false 8580 := B.mul v502 v504 rfl
  have v506 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,19,6,0,7,1,18,3,4,20,3,4,20,19]) false
        9368 := charged B (digits [18,21,5,2,21,5,2,19]) v505 rfl (by decide +kernel)
  have v507 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,19,7,18,3,4,20,19]) false 9420 :=
        charged B (digits [18,21,5,2,19]) v47 rfl (by decide +kernel)
  have v508 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,3,4,20,19,9]) false 40264 :=
        B.mul v507 v128 rfl
  have v509 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,19,9,18,3,4,20,19]) false 31454 :=
        charged B (digits [18,21,5,2,19]) v128 rfl (by decide +kernel)
  have v510 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1]) false 36550 :=
        B.mul v509 v397 rfl
  have v511 : B.Cell (digits [8,18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1,9]) false 36606 :=
        charged B (digits [8]) v510 rfl (by decide +kernel)
  have v512 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,18,3,4,20,3,4,20,19,1,9]) false 76870 :=
        B.mul v508 v511 rfl
  have v513 : B.Cell (digits [8,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) false 40264 :=
        B.inv v508 rfl
  have v514 : B.Cell (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8]) false 41896 :=
        charged B (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) v513 rfl (by decide +kernel)
  have v515 : B.Cell (digits [8,0,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8,1,9]) false 42008
        := charged B (digits [8,0]) v514 rfl (by decide +kernel)
  have v516 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,18,3,4,20,3,4,20,19,8,1,9]) false 118878
        := B.mul v512 v515 rfl
  have v517 : B.Cell (digits [0,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) false 36550 :=
        B.inv v510 rfl
  have v518 : B.Cell (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0]) false 38260 :=
        charged B (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) v517 rfl (by decide +kernel)
  have v519 : B.Cell (digits [8,0,9,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        38428 := charged B (digits [8,0,9]) v518 rfl (by decide +kernel)
  have v520 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        157306 := B.mul v516 v519 rfl
  have v521 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,0,8,1,9]) false 166674
        := B.mul v506 v520 rfl
  have v522 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 167418 :=
        B.mul v521 v247 rfl
  have v523 : B.Cell (digits [0,19,6,18,7,1]) false 732 := charged B (digits [0]) v49 rfl (by decide +kernel)
  have v524 : B.Cell (digits [19,0,6,18,7,1]) false 4005 := B.mul v13 v523 rfl
  have v525 : B.Cell (digits [0,19,1,18]) false 3273 := B.inv v13 rfl
  have v526 : B.Cell (digits [19,1,18,0]) false 3761 := charged B (digits [19,1,18]) v525 rfl (by decide +kernel)
  have v527 : B.Cell (digits [0,6,19,1,18,0,7,1]) false 3951 := charged B (digits [0,6]) v526 rfl (by decide +kernel)
  have v528 : B.Cell (digits [19,0,6,1,18,0,7,1]) false 7956 := B.mul v524 v527 rfl
  have v529 : B.Cell (digits [6,19,7,18]) false 676 := B.inv v49 rfl
  have v530 : B.Cell (digits [19,7,18,6]) false 1242 := charged B (digits [19,7,18]) v529 rfl (by decide +kernel)
  have v531 : B.Cell (digits [0,6,1,19,7,18,6,0,7,1]) false 1488 := charged B (digits [0,6,1]) v530 rfl (by decide +kernel)
  have v532 : B.Cell (digits [19,0,6,1,7,18,6,0,7,1]) false 9444 := B.mul v528 v531 rfl
  have v533 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,6,0,7,1,3,4,20,3,4,20]) false 9800 :=
        charged B (digits [21,5,2,21,5,2]) v532 rfl (by decide +kernel)
  have v534 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,7,3,4,20]) false 4645 := charged B (digits
        [21,5,2]) v43 rfl (by decide +kernel)
  have v535 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,3,4,20,9]) false 33801 := B.mul v534 v124 rfl
  have v536 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,9,3,4,20]) false 29334 := charged B (digits
        [21,5,2]) v124 rfl (by decide +kernel)
  have v537 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,3,4,20,1]) false 30145 := B.mul v536 v228 rfl
  have v538 : B.Cell (digits [8,21,5,2,21,5,2,6,3,4,20,3,4,20,1,9]) false 30201 := charged B (digits
        [8]) v537 rfl (by decide +kernel)
  have v539 : B.Cell (digits [21,5,2,21,5,2,0,6,3,4,20,3,4,20,1,9]) false 64002 := B.mul v535
        v538 rfl
  have v540 : B.Cell (digits [8,21,5,2,21,5,2,1,3,4,20,3,4,20]) false 33801 := B.inv v535 rfl
  have v541 : B.Cell (digits [21,5,2,21,5,2,1,3,4,20,3,4,20,8]) false 34569 := charged B (digits
        [21,5,2,21,5,2,1,3,4,20,3,4,20]) v540 rfl (by decide +kernel)
  have v542 : B.Cell (digits [8,0,21,5,2,21,5,2,1,3,4,20,3,4,20,8,1,9]) false 34681 := charged B
        (digits [8,0]) v541 rfl (by decide +kernel)
  have v543 : B.Cell (digits [21,5,2,21,5,2,0,6,1,3,4,20,3,4,20,8,1,9]) false 98683 := B.mul
        v539 v542 rfl
  have v544 : B.Cell (digits [0,21,5,2,21,5,2,7,3,4,20,3,4,20]) false 30145 := B.inv v537 rfl
  have v545 : B.Cell (digits [21,5,2,21,5,2,7,3,4,20,3,4,20,0]) false 30991 := charged B (digits
        [21,5,2,21,5,2,7,3,4,20,3,4,20]) v544 rfl (by decide +kernel)
  have v546 : B.Cell (digits [8,0,9,21,5,2,21,5,2,7,3,4,20,3,4,20,0,8,1,9]) false 31159 := charged B
        (digits [8,0,9]) v545 rfl (by decide +kernel)
  have v547 : B.Cell (digits [21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,0,8,1,9]) false 129842 :=
        B.mul v543 v546 rfl
  have v548 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,0,8,1,9]) false 139642
        := B.mul v533 v547 rfl
  have v549 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 140386 :=
        B.mul v548 v247 rfl
  have forward0 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,7,3,4,20]) false 4645 := charged B (digits [21,5,2]) v43 rfl (by decide +kernel)
  have forward1 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,3,4,20,9]) false 33801 := B.mul forward0 v124 rfl
  have forward2 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,1,3,4,20,3,4,20,19]) false 3845 := charged B (digits [18,21,5,2,21,5,2]) v13 rfl (by decide +kernel)
  have forward3 : B.Cell (digits [18,21,5,2,21,5,2,0,3,4,20,3,4,20,9,19]) false 34017 := charged B (digits [18]) forward1 rfl (by decide +kernel)
  have forward4 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,3,4,20,9,19]) false 37862 := B.mul forward2 forward3 rfl
  have forward5 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,3,4,20,19,9]) false 38264 := B.mul forward4 v127 rfl
  have forward6 : B.Cell (digits [18,3,4,20,0,21,5,2,9,19]) false 1113 := charged B (digits [18]) v293 rfl (by decide +kernel)
  have forward7 : B.Cell (digits [18,3,4,20,0,21,5,2,19,9]) false 1515 := B.mul forward6 v127 rfl
  have forward8 : B.Cell (digits [3,4,20,19,0,18,1,21,5,2]) false 3451 := charged B (digits [3,4,20]) v13 rfl (by decide +kernel)
  have forward9 : B.Cell (digits [3,4,20,19,0,18,21,5,2,9]) false 4348 := B.mul forward8 v293 rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor
    · have b : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 8810 :=
        B.rest v47 rfl (by decide)
      have v := (good _ _).mp b
      change R 8810 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))))))))))) 1 at v
      change R 8810 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X 10)⁻¹ *
          (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,0,3,4,20,7]) false 4467 :=
        B.rest v43 rfl (by decide)
      have v := (good _ _).mp b
      change R 4467 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 4467 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 3))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          3))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 30844 :=
        B.rest v128 rfl (by decide)
      have v := (good _ _).mp b
      change R 30844 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))))))))))) 1 at v
      change R 30844 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X 10)⁻¹ *
          (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,6,3,4,20,9]) false 29156 :=
        B.rest v124 rfl (by decide)
      have v := (good _ _).mp b
      change R 29156 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          4)⁻¹ * (1))))))))) 1 at v
      change R 29156 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 4))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          4))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          4)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X
          2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ *
          (X 1))⁻¹ * ((X 9))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X
          1) * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) *
          (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 51893 :=
        B.rest v178 rfl (by decide)
      have v := (good _ _).mp b
      change R 51893 ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 51893 (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹) * ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹)⁻¹) 1
      have hw : (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) *
          ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹) =
          ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 52109 :=
        B.rest v180 rfl (by decide)
      have v := (good _ _).mp b
      change R 52109 ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 52109 (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹)⁻¹) 1
      have hw : (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)
          * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹)
          = ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,8,3,11]) false 241 :=
        B.rest v181 rfl (by decide)
      have v := (good _ _).mp b
      change R 241 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 241 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,8,3,11]) false 241 :=
        B.rest v181 rfl (by decide)
      have v := (good _ _).mp b
      change R 241 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 241 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 298 :=
        B.rest v88 rfl (by decide)
      have v := (good _ _).mp b
      change R 298 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 298 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 298 :=
        B.rest v88 rfl (by decide)
      have v := (good _ _).mp b
      change R 298 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 298 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 107830 :=
        B.rest v218 rfl (by decide)
      have v := (good _ _).mp b
      change R 107830 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
          0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          (1))))))))))))))))))))))) 1 at v
      change R 107830 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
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
    · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 107830 :=
        B.rest v218 rfl (by decide)
      have v := (good _ _).mp b
      change R 107830 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
          0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          (1))))))))))))))))))))))) 1 at v
      change R 107830 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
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
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
      have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
      have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 24288 :=
        B.rest v219 rfl (by decide)
      have v := (good _ _).mp b
      change R 24288 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
          at v
      change R 24288 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
      have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
          * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 24288 :=
        B.rest v219 rfl (by decide)
      have v := (good _ _).mp b
      change R 24288 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
          at v
      change R 24288 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
      have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
          * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,2,2]) false 301 :=
        B.rest v198 rfl (by decide)
      have v := (good _ _).mp b
      change R 301 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 301 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 301 :=
        B.rest v198 rfl (by decide)
      have v := (good _ _).mp b
      change R 301 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 301 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,6,3,7]) false 6230 :=
        B.rest v66 rfl (by decide)
      have v := (good _ _).mp b
      change R 6230 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 6230 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,6,3,7]) false 6230 :=
        B.rest v66 rfl (by decide)
      have v := (good _ _).mp b
      change R 6230 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 6230 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [8,10,9,11]) false 210 :=
        B.rest v220 rfl (by decide)
      have v := (good _ _).mp b
      change R 210 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 210 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [8,10,9,11]) false 210 :=
        B.rest v220 rfl (by decide)
      have v := (good _ _).mp b
      change R 210 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 210 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 29854 :=
        B.rest v264 rfl (by decide)
      have v := (good _ _).mp b
      change R 29854 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          0)⁻¹ * (1))))))))) 1 at v
      change R 29854 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
          * ((X 0)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 29854 :=
        B.rest v264 rfl (by decide)
      have v := (good _ _).mp b
      change R 29854 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          0)⁻¹ * (1))))))))) 1 at v
      change R 29854 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
          * ((X 0)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 49380 :=
        B.rest v328 rfl (by decide)
      have v := (good _ _).mp b
      change R 49380 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 49380 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
          (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
          0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 49380 :=
        B.rest v328 rfl (by decide)
      have v := (good _ _).mp b
      change R 49380 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 49380 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
          (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
          0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,14,5]) false 6262 :=
        B.rest v347 rfl (by decide)
      have v := (good _ _).mp b
      change R 6262 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 6262 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [15,4,14,5]) false 6262 :=
        B.rest v347 rfl (by decide)
      have v := (good _ _).mp b
      change R 6262 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 6262 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 21607 :=
        B.rest v388 rfl (by decide)
      have v := (good _ _).mp b
      change R 21607 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 21607 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 21607 :=
        B.rest v388 rfl (by decide)
      have v := (good _ _).mp b
      change R 21607 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 21607 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,13,15]) false 232 :=
        B.rest v389 rfl (by decide)
      have v := (good _ _).mp b
      change R 232 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
      change R 232 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,13,15]) false 232 :=
        B.rest v389 rfl (by decide)
      have v := (good _ _).mp b
      change R 232 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
      change R 232 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,0,5,1]) false 190 :=
        B.rest v35 rfl (by decide)
      have v := (good _ _).mp b
      change R 190 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
      change R 190 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,0,5,1]) false 190 :=
        B.rest v35 rfl (by decide)
      have v := (good _ _).mp b
      change R 190 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
      change R 190 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,6,5,7]) false 24368 :=
        B.rest v116 rfl (by decide)
      have v := (good _ _).mp b
      change R 24368 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 24368 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,6,5,7]) false 24368 :=
        B.rest v116 rfl (by decide)
      have v := (good _ _).mp b
      change R 24368 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 24368 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,8,5,9]) false 198 :=
        B.rest v390 rfl (by decide)
      have v := (good _ _).mp b
      change R 198 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 198 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,8,5,9]) false 198 :=
        B.rest v390 rfl (by decide)
      have v := (good _ _).mp b
      change R 198 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 198 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 241 :=
        B.rest v391 rfl (by decide)
      have v := (good _ _).mp b
      change R 241 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 241 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 241 :=
        B.rest v391 rfl (by decide)
      have v := (good _ _).mp b
      change R 241 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 241 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 32210 :=
        B.rest v410 rfl (by decide)
      have v := (good _ _).mp b
      change R 32210 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹
          * ((X 3)⁻¹ * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ *
          (1)))))))))))))))) 1 at v
      change R 32210 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) = ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 12794 :=
        B.rest v412 rfl (by decide)
      have v := (good _ _).mp b
      change R 12794 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) 1 at v
      change R 12794 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X
          10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 10)⁻¹
          * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) = ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X
          0)⁻¹ * ((X 3)⁻¹ * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
      have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
      have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 53141 :=
        B.rest v438 rfl (by decide)
      have v := (good _ _).mp b
      change R 53141 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
          (1)))))))) 1 at v
      change R 53141 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
          ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 53141 :=
        B.rest v438 rfl (by decide)
      have v := (good _ _).mp b
      change R 53141 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
          (1)))))))) 1 at v
      change R 53141 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
          ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹) 1
      have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹) 1
      have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 6985 :=
        B.rest v461 rfl (by decide)
      have v := (good _ _).mp b
      change R 6985 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X
          5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
      change R 6985 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
          ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
          2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 6985 :=
        B.rest v461 rfl (by decide)
      have v := (good _ _).mp b
      change R 6985 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X
          5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
      change R 6985 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
          ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
          2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) *
          (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
      have hw : (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) * (X
          2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X
          9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
      have hw : (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9)⁻¹ *
          (X 2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 3930 :=
        B.rest v473 rfl (by decide)
      have v := (odd _ _).mp b
      change R 3930 ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X
          2)⁻¹ * ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ *
          (1))))))))))))))))) j at v
      change R 3930 (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) *
          ((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) j
      have hw : (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X
          5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = ((X 5) *
          ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5) * ((X 2)
          * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * (1))))))))))))))))) :=
          by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 4370 :=
        B.rest v475 rfl (by decide)
      have v := (odd _ _).mp b
      change R 4370 ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X
          2)⁻¹ * ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ *
          (1))))))))))))))))) j at v
      change R 4370 (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) *
          ((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) j
      have hw : (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X
          5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = ((X 5) *
          ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5) * ((X 2)
          * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * (1))))))))))))))))) :=
          by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 0 (1) 1 at v
      change R 0 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 501 :=
        B.rest v476 rfl (by decide)
      have v := (good _ _).mp b
      change R 501 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 501 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 501 :=
        B.rest v476 rfl (by decide)
      have v := (good _ _).mp b
      change R 501 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 501 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,39]) false 445 :=
        B.rest v478 rfl (by decide)
      have v := (good _ _).mp b
      change R 445 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 445 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,39]) false 445 :=
        B.rest v478 rfl (by decide)
      have v := (good _ _).mp b
      change R 445 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 445 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 0 :=
        B.rest v129 rfl (by decide)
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
        B.rest v129 rfl (by decide)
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
    · have b : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 31085 :=
        B.rest v484 rfl (by decide)
      have v := (good _ _).mp b
      change R 31085 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0)
          * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 31085 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          3))⁻¹) 1
      have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          3))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 33860 :=
        B.rest v489 rfl (by decide)
      have v := (good _ _).mp b
      change R 33860 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
          0) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹
          * (1))))))))))))))))) 1 at v
      change R 33860 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
    · have b : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 16374 :=
        B.rest v494 rfl (by decide)
      have v := (good _ _).mp b
      change R 16374 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3)
          * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 16374 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          4))⁻¹) 1
      have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          4))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 6462 :=
        B.rest v498 rfl (by decide)
      have v := (good _ _).mp b
      change R 6462 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
          3) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 4)⁻¹
          * (1))))))))))))))))) 1 at v
      change R 6462 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
    · have b : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 167418 :=
        B.rest v522 rfl (by decide)
      have v := (good _ _).mp b
      change R 167418 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X
          0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) *
          ((X 10) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
      change R 167418 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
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
    · have b : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 140386 :=
        B.rest v549 rfl (by decide)
      have v := (good _ _).mp b
      change R 140386 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ *
          ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹
          * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
      change R 140386 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
          ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 11))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X 0)
          * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ *
          (X 2)⁻¹ * (X 1))⁻¹ * ((X 11))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹
          * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X
          2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v

  · have q := (good _ _).mp v215
    change R 35139 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * 1))))))))))))))))))) 1 at q
    simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc] using q
  · have q := (good _ _).mp v33
    change R 3664 ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 0)⁻¹ * 1)))) 1 at q
    simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc] using q
  · have q := (good _ _).mp v11
    change R 3057 ((X 9) * ((X 0) * ((X 9)⁻¹ * ((X 0)⁻¹ * 1)))) 1 at q
    simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc] using q
  · have q := (good _ _).mp v165
    change R 29387 ((X 9) * ((X 1) * ((X 9)⁻¹ * ((X 1)⁻¹ * 1)))) 1 at q
    simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc] using q

  · have q := (good _ _).mp forward5
    change R 38264 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))))))))))))))))) 1 at q
    simpa only [mul_one,mul_assoc] using q
  · have q := (good _ _).mp forward1
    change R 33801 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 4)⁻¹ * (1))))))))))))))) 1 at q
    simpa only [mul_one,mul_assoc] using q
  · have q := (good _ _).mp forward7
    change R 1515 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))))))))) 1 at q
    simpa only [mul_one,mul_assoc] using q
  · have q := (good _ _).mp forward9
    change R 4348 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 4)⁻¹ * (1))))))))))) 1 at q
    simpa only [mul_one,mul_assoc] using q

theorem flags {d k : ℕ} {η : ℝ} {Z : Rect d k}
    {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Moves Z η (LaneBraid.fee i) (X i) (Y i)) (he : 0 ≤ η)
    (h : RillBraid.Inputs (Bound Z η) X (-1)) :
    Local (Bound Z η) X (-1) :=
  derive X (weightedBook m he) (-1) (Bound Z η) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) h

#print axioms flags
end
end MIPStar.Connes.Phase3Gap.CruxFlags
