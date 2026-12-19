import Connes.Phase3Gap.Fare
import Connes.Phase3Gap.RushSaber

/-! Reuse the signed reductions with the sum of the actual generator
costs on each conjugating word. All subsequent bounds are kernel checked. -/
namespace MIPStar.Connes.Phase3Gap.Precut
open Square Crest BlockBias.Saber Fare
open Fuse (digits)
noncomputable section
set_option maxRecDepth 32768

/-- Keep the word identity and its numeric charge as separate obligations. -/
theorem charged {G : Type} [Group G] {X : Fin 20 → G} (B : Book X RushSaber.fee)
    {u w : Fuse.Code 20} {f : Bool} {a b : ℕ} (z : Fuse.Code 20) (x : B.Cell u f a)
    (e : Fuse.clean (z++u++Fuse.back z) = Fuse.clean w)
    (c : a+2*fare RushSaber.fee z = b) : B.Cell w f b := by
  subst b
  exact B.act z x e

variable {G : Type} [Group G]

structure Seed (R : ℕ → G → G → Prop) (X : Fin 48 → G) (j : G) : Prop where
  c0 : R 167687 ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R 159807 ((X 27) * (X 24) * (X 27)⁻¹ * (X 28)⁻¹) 1
  c2 : R 406557 ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c3 : R 402229 ((X 27) * (X 28) * (X 27)⁻¹ * (X 29)⁻¹) 1
  c4 : R 0 ((X 3) * (X 10) * (X 27)⁻¹ * (X 10)⁻¹) 1
  c5 : R 0 ((X 27) * (X 34) * (X 3)⁻¹ * (X 34)⁻¹) 1
  c6 : R 78748 ((X 10) * (X 41) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c7 : R 78806 ((X 34) * (X 17) * (X 34)⁻¹ * (X 41)⁻¹) 1
  c8 : R 4175 ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c9 : R 4175 ((X 25) * (X 29) * (X 25)⁻¹ * (X 30)⁻¹) 1
  c10 : R 34721 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c11 : R 34721 ((X 25) * (X 26) * (X 25)⁻¹ * (X 31)⁻¹) 1
  c14 : R 0 ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c15 : R 0 ((X 24) * (X 24) * (X 24) * (X 42)⁻¹) 1
  c16 : R 169578 ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c17 : R 169578 ((X 42) * (X 42) * (X 41) * (X 25)⁻¹) 1
  c20 : R 78336 ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c21 : R 78336 ((X 25) * (X 28) * (X 25)⁻¹ * (X 28)⁻¹) 1
  c22 : R 46886 ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c23 : R 46886 ((X 29) * (X 30) * (X 29)⁻¹ * (X 30)⁻¹) 1
  c24 : R 0 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c25 : R 0 ((X 28) * (X 24) * (X 28)⁻¹ * (X 43)⁻¹) 1
  c26 : R 774772 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c27 : R 774772 ((X 35)⁻¹ * (X 24) * (X 35) * (X 24)⁻¹) 1
  c28 : R 2887588 ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c29 : R 2887588 ((X 35) * (X 28) * (X 35)⁻¹ * (X 28)⁻¹) 1
  c30 : R 0 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c31 : R 0 ((X 31) * (X 26) * (X 31)⁻¹ * (X 44)⁻¹) 1
  c32 : R 31690 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c33 : R 31690 ((X 32)⁻¹ * (X 26) * (X 32) * (X 26)⁻¹) 1
  c34 : R 0 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c35 : R 0 ((X 25) * (X 32) * (X 25)⁻¹ * (X 33)⁻¹) 1
  c36 : R 393074 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c37 : R 393074 ((X 33) * (X 32) * (X 33)⁻¹ * (X 45)⁻¹) 1
  c38 : R 612 ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c39 : R 612 ((X 31) * (X 32) * (X 31)⁻¹ * (X 32)⁻¹) 1
  c40 : R 128798 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c41 : R 128798 ((X 26) * (X 24) * (X 26)⁻¹ * (X 24)⁻¹) 1
  c42 : R 319832 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c43 : R 319832 ((X 26) * (X 28) * (X 26)⁻¹ * (X 28)⁻¹) 1
  c44 : R 8020 ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c45 : R 8020 ((X 26) * (X 29) * (X 26)⁻¹ * (X 29)⁻¹) 1
  c46 : R 564 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c47 : R 564 ((X 31) * (X 29) * (X 31)⁻¹ * (X 29)⁻¹) 1
  c48 : R 0 ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c49 : R 0 ((X 26) * (X 30) * (X 26)⁻¹ * (X 39)⁻¹) 1
  c50 : R 394529 ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c51 : R 363137 ((X 27)⁻¹ * (X 35) * (X 27) * (X 36)⁻¹) 1
  c52 : R 0 ((X 6) * (X 4) * (X 23)⁻¹) 1
  c53 : R 0 ((X 30) * (X 28) * (X 47)⁻¹) 1
  c54 : R 676479 ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c55 : R 676479 ((X 28) * (X 30) * (X 47)⁻¹ * (X 37)⁻¹) 1
  c56 : R 0 ((X 13) * (X 12) * (X 22)⁻¹) 1
  c57 : R 0 ((X 37) * (X 36) * (X 46)⁻¹) 1
  c58 : R 578417 ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c59 : R 578417 ((X 36) * (X 37) * (X 46)⁻¹ * (X 39)⁻¹) 1
  c60 : R 0 ((X 2) * (X 10) * (X 26)⁻¹ * (X 14)⁻¹) 1
  c61 : R 0 ((X 26) * (X 34) * (X 2)⁻¹ * (X 38)⁻¹) 1
  c62 : R 0 ((X 6) * (X 14) * (X 30)⁻¹ * (X 16)⁻¹) 1
  c63 : R 0 ((X 30) * (X 38) * (X 6)⁻¹ * (X 40)⁻¹) 1
  c64 : R 50338 ((X 16) * (X 38) * (X 40)⁻¹ * (X 14)⁻¹) j
  c65 : R 54808 ((X 40) * (X 14) * (X 16)⁻¹ * (X 38)⁻¹) j
  c66 : R 0 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c67 : R 0 ((X 35)⁻¹ * (X 24) * (X 43)⁻¹) 1
  c68 : R 8930 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c69 : R 8930 ((X 32)⁻¹ * (X 26) * (X 44)⁻¹) 1
  c70 : R 404 ((X 7) * (X 8) * (X 21)⁻¹) 1
  c71 : R 404 ((X 31) * (X 32) * (X 45)⁻¹) 1
  c72 : R 0 ((X 3) * (X 3) * (X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 10)⁻¹) 1
  c73 : R 0 ((X 27) * (X 27) * (X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 34)⁻¹) 1
  c74 : R 442743 ((X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 24) * (X 27) * (X 27) * (X 10)⁻¹ * (X 4)⁻¹) 1
  c75 : R 431695 ((X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 0) * (X 3) * (X 3) * (X 34)⁻¹ * (X 28)⁻¹) 1
  c76 : R 200675 ((X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 28) * (X 27) * (X 27) * (X 10)⁻¹ * (X 5)⁻¹) 1
  c77 : R 182991 ((X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 4) * (X 3) * (X 3) * (X 34)⁻¹ * (X 29)⁻¹) 1
  c78 : R 2053491 ((X 3) * (X 3) * (X 34)⁻¹ * (X 35) * (X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 12)⁻¹) 1
  c79 : R 2004555 ((X 27) * (X 27) * (X 10)⁻¹ * (X 11) * (X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 36)⁻¹) 1

set_option maxHeartbeats 22000000 in
theorem derive {G : Type} [Group G] (X : Fin 20 → G) (B : Book X RushSaber.fee) (j : G)
    (R : ℕ → G → G → Prop) (good : ∀ r p, B.defect false r p ↔ R r p 1)
    (odd : ∀ r p, B.defect true r p ↔ R r p j) (h : RushSaber.Inputs R X j) :
    Seed R (restore X) j := by
  have v0 : B.Cell (digits [32,32,32,1]) false 835 := by
    apply (good _ _).mpr
    change R 835 ((X 16) * ((X 16) * ((X 16) * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c7
  have v1 : B.Cell (digits [0,33,33,33]) false 835 := B.inv v0 rfl
  have v2 : B.Cell (digits [18,0,33,33,33,19]) false 893 := charged B (digits [18]) v1 rfl (by decide +kernel)
  have v3 : B.Cell (digits [1,32,32,32]) false 893 := charged B (digits [1]) v0 rfl (by decide +kernel)
  have v4 : B.Cell (digits [18,32,32,32,19,1,32,32,32,18,33,33,33,19]) false 1183 := charged B
        (digits [18,32,32,32,19]) v3 rfl (by decide +kernel)
  have v5 : B.Cell (digits [18,0,19,1,32,32,32,18,33,33,33,19]) false 2076 := B.mul v2 v4 rfl
  have v6 : B.Cell (digits [18,32,19,33]) false 690 := by
    apply (good _ _).mpr
    change R 690 ((X 9) * ((X 16) * ((X 9)⁻¹ * ((X 16)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c3
  have v7 : B.Cell (digits [32,18,32,19,33,33]) false 748 := charged B (digits [32]) v6 rfl (by decide +kernel)
  have v8 : B.Cell (digits [18,32,32,19,33,33]) false 1438 := B.mul v6 v7 rfl
  have v9 : B.Cell (digits [32,32,18,32,19,33,33,33]) false 806 := charged B (digits [32,32]) v6 rfl (by decide +kernel)
  have v10 : B.Cell (digits [18,32,32,32,19,33,33,33]) false 2244 := B.mul v8 v9 rfl
  have v11 : B.Cell (digits [18,0,19,1]) false 4320 := B.mul v5 v10 rfl
  have v12 : B.Cell (digits [0,18,1,19]) false 4320 := B.inv v11 rfl
  have v13 : B.Cell (digits [19,0,18,1]) false 4378 := charged B (digits [19]) v12 rfl (by decide +kernel)
  have v14 : B.Cell (digits [18,21,5,2,19,0,18,1,3,4,20,19]) false 6700 := charged B (digits
        [18,21,5,2]) v13 rfl (by decide +kernel)
  have v15 : B.Cell (digits [34,32,34,3]) false 2395 := by
    apply (good _ _).mpr
    change R 2395 ((X 17) * ((X 16) * ((X 17) * ((X 1)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c9
  have v16 : B.Cell (digits [2,35,33,35]) false 2395 := B.inv v15 rfl
  have v17 : B.Cell (digits [0,0,0,35]) false 976 := by
    apply (good _ _).mpr
    change R 976 ((X 0) * ((X 0) * ((X 0) * ((X 17)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c8
  have v18 : B.Cell (digits [34,1,1,1]) false 976 := B.inv v17 rfl
  have v19 : B.Cell (digits [32,32,32,0,33,33,33,33,33,33]) false 1009 := charged B (digits
        [32,32,32]) v1 rfl (by decide +kernel)
  have v20 : B.Cell (digits [0,0,33,33,33,33,33,33]) false 1844 := B.mul v1 v19 rfl
  have v21 : B.Cell (digits [32,32,32,32,32,32,0,33,33,33,33,33,33,33,33,33]) false 1183 := charged B
        (digits [32,32,32,32,32,32]) v1 rfl (by decide +kernel)
  have v22 : B.Cell (digits [0,0,0,33,33,33,33,33,33,33,33,33]) false 3027 := B.mul v20 v21 rfl
  have v23 : B.Cell (digits [34,33,33,33,33,33,33,33,33,33]) false 4003 := B.mul v18 v22 rfl
  have v24 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,34,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 4583 := charged B (digits [32,32,32,32,32,32,32,32,32,32])
        v23 rfl (by decide +kernel)
  have v25 : B.Cell (digits
        [34,32,34,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 8586 := B.mul
        v23 v24 rfl
  have v26 : B.Cell (digits [2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false
        10981 := B.mul v16 v25 rfl
  have v27 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33]) false 1937 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v1 rfl (by decide +kernel)
  have v28 : B.Cell (digits [2,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33]) false 12918 := B.mul v26 v27 rfl
  have v29 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3]) false
        10981 := B.inv v26 rfl
  have v30 : B.Cell (digits [3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false
        11645 := charged B (digits [3]) v29 rfl (by decide +kernel)
  have v31 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         3,33,33,33]) false 12921 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v30 rfl (by decide +kernel)
  have v32 : B.Cell (digits [2,0,3,33,33,33]) false 25839 := B.mul v28 v31 rfl
  have v33 : B.Cell (digits [2,0,3,1]) false 26674 := B.mul v32 v0 rfl
  have v34 : B.Cell (digits [21,5,2,0,3,1,4,20]) false 28274 := charged B (digits [21,5]) v33 rfl (by decide +kernel)
  have v35 : B.Cell (digits [16,16,3]) false 7747 := by
    apply (good _ _).mpr
    change R 7747 ((X 8) * ((X 8) * ((X 1)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c17
  have v36 : B.Cell (digits [2,17,17]) false 7747 := B.inv v35 rfl
  have v37 : B.Cell (digits [17,17,2]) false 9747 := charged B (digits [17,17]) v36 rfl (by decide +kernel)
  have v38 : B.Cell (digits [2,4,17,17,2,5,3]) false 11953 := charged B (digits [2,4]) v37 rfl (by decide +kernel)
  have v39 : B.Cell (digits [16,16,4,17,17,2,5,3]) false 19700 := B.mul v35 v38 rfl
  have v40 : B.Cell (digits [2,4,3,16,16,5,17,17]) false 19700 := B.inv v39 rfl
  have v41 : B.Cell (digits [16,4,17,14]) false 7787 := by
    apply (good _ _).mpr
    change R 7787 ((X 8) * ((X 2) * ((X 8)⁻¹ * ((X 7) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c19
  have v42 : B.Cell (digits [16,16,4,17,14,17]) false 8787 := charged B (digits [16]) v41 rfl (by decide +kernel)
  have v43 : B.Cell (digits [2,4,3,16,14,17]) false 28487 := B.mul v40 v42 rfl
  have v44 : B.Cell (digits [16,14,17,12]) false 4176 := by
    apply (good _ _).mpr
    change R 4176 ((X 8) * ((X 7) * ((X 8)⁻¹ * ((X 6) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c15
  have v45 : B.Cell (digits [13,16,15,17]) false 4176 := B.inv v44 rfl
  have v46 : B.Cell (digits [16,15,17,13]) false 6234 := charged B (digits [16,15,17]) v45 rfl (by decide +kernel)
  have v47 : B.Cell (digits [2,4,3,13]) false 34721 := B.mul v43 v46 rfl
  have v48 : B.Cell (digits [12,2,0,3,1,13]) false 26742 := charged B (digits [12]) v33 rfl (by decide +kernel)
  have v49 : B.Cell (digits [2,4,0,3,1,13]) false 61463 := B.mul v47 v48 rfl
  have v50 : B.Cell (digits [12,2,5,3]) false 34721 := B.inv v47 rfl
  have v51 : B.Cell (digits [2,5,3,12]) false 37591 := charged B (digits [2,5,3]) v50 rfl (by decide +kernel)
  have v52 : B.Cell (digits [12,0,2,5,3,12,1,13]) false 37717 := charged B (digits [12,0]) v51 rfl (by decide +kernel)
  have v53 : B.Cell (digits [2,4,0,5,3,12,1,13]) false 99180 := B.mul v49 v52 rfl
  have v54 : B.Cell (digits [0,2,1,3]) false 26674 := B.inv v33 rfl
  have v55 : B.Cell (digits [2,1,3,0]) false 28060 := charged B (digits [2,1,3]) v54 rfl (by decide +kernel)
  have v56 : B.Cell (digits [12,0,13,2,1,3,0,12,1,13]) false 28254 := charged B (digits [12,0,13])
        v55 rfl (by decide +kernel)
  have v57 : B.Cell (digits [2,4,0,5,1,3,0,12,1,13]) false 127434 := B.mul v53 v56 rfl
  have v58 : B.Cell (digits [12,0,13,1]) false 700 := by
    apply (good _ _).mpr
    change R 700 ((X 6) * ((X 0) * ((X 6)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c16
  have v59 : B.Cell (digits [2,4,0,5,1,3]) false 128134 := B.mul v57 v58 rfl
  have v60 : B.Cell (digits [4,0,5,1]) false 128798 := charged B (digits [3]) v59 rfl (by decide +kernel)
  have v61 : B.Cell (digits [0,4,1,5]) false 128798 := B.inv v60 rfl
  have v62 : B.Cell (digits [5,0,4,1]) false 130340 := charged B (digits [5]) v61 rfl (by decide +kernel)
  have v63 : B.Cell (digits [21,5,0,4,1,20]) false 130398 := charged B (digits [21]) v62 rfl (by decide +kernel)
  have v64 : B.Cell (digits [21,5,2,0,3,4,1,20]) false 158672 := B.mul v34 v63 rfl
  have v65 : B.Cell (digits [20,6,21,1]) false 1077 := by
    apply (good _ _).mpr
    change R 1077 ((X 10) * ((X 3) * ((X 10)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c0
  have v66 : B.Cell (digits [0,20,7,21]) false 1077 := B.inv v65 rfl
  have v67 : B.Cell (digits [21,0,20,7]) false 1135 := charged B (digits [21]) v66 rfl (by decide +kernel)
  have v68 : B.Cell (digits [21,5,2,0,3,4,20,7]) false 159807 := B.mul v64 v67 rfl
  have v69 : B.Cell (digits [18,21,5,2,0,3,4,20,7,19]) false 159865 := charged B (digits [18]) v68 rfl (by decide +kernel)
  have v70 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,7,19]) false 166565 := B.mul v14 v69 rfl
  have v71 : B.Cell (digits [18,6,19,7]) false 1122 := by
    apply (good _ _).mpr
    change R 1122 ((X 9) * ((X 3) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c12
  have v72 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 167687 := B.mul v70 v71 rfl
  have v73 : B.Cell (digits [6,18,7,19]) false 1122 := B.inv v71 rfl
  have v74 : B.Cell (digits [19,6,18,7]) false 1180 := charged B (digits [19]) v73 rfl (by decide +kernel)
  have v75 : B.Cell (digits [18,21,5,2,19,6,18,7,3,4,20,19]) false 3502 := charged B (digits
        [18,21,5,2]) v74 rfl (by decide +kernel)
  have v76 : B.Cell (digits [2,6,17,17,2,7,3]) false 10611 := charged B (digits [2,6]) v37 rfl (by decide +kernel)
  have v77 : B.Cell (digits [16,16,6,17,17,2,7,3]) false 18358 := B.mul v35 v76 rfl
  have v78 : B.Cell (digits [2,6,3,16,16,7,17,17]) false 18358 := B.inv v77 rfl
  have v79 : B.Cell (digits [16,6,17,0]) false 4415 := by
    apply (good _ _).mpr
    change R 4415 ((X 8) * ((X 3) * ((X 8)⁻¹ * ((X 0) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c5
  have v80 : B.Cell (digits [16,16,6,17,0,17]) false 5415 := charged B (digits [16]) v79 rfl (by decide +kernel)
  have v81 : B.Cell (digits [2,6,3,16,0,17]) false 23773 := B.mul v78 v80 rfl
  have v82 : B.Cell (digits [2,0,17,17,2,1,3]) false 10469 := charged B (digits [2,0]) v37 rfl (by decide +kernel)
  have v83 : B.Cell (digits [16,16,0,17,17,2,1,3]) false 18216 := B.mul v35 v82 rfl
  have v84 : B.Cell (digits [16,16,0,17,17,1]) false 44890 := B.mul v83 v33 rfl
  have v85 : B.Cell (digits [1,16,7,17]) false 4415 := B.inv v79 rfl
  have v86 : B.Cell (digits [16,7,17,1]) false 6615 := charged B (digits [16,7,17]) v85 rfl (by decide +kernel)
  have v87 : B.Cell (digits [0,16,6,17]) false 6615 := B.inv v86 rfl
  have v88 : B.Cell (digits [16,16,0,17,6,17]) false 51505 := B.mul v84 v87 rfl
  have v89 : B.Cell (digits [16,0,17,6]) false 52505 := charged B (digits [17]) v88 rfl (by decide +kernel)
  have v90 : B.Cell (digits [7,16,1,17]) false 52505 := B.inv v89 rfl
  have v91 : B.Cell (digits [16,1,17,7]) false 54563 := charged B (digits [16,1,17]) v90 rfl (by decide +kernel)
  have v92 : B.Cell (digits [2,6,3,7]) false 78336 := B.mul v81 v91 rfl
  have v93 : B.Cell (digits [21,5,2,6,3,7,4,20]) false 79936 := charged B (digits [21,5]) v92 rfl (by decide +kernel)
  have v94 : B.Cell (digits [15,16,6,17,0,14]) false 4473 := charged B (digits [15]) v79 rfl (by decide +kernel)
  have v95 : B.Cell (digits [16,4,6,17,0,14]) false 12260 := B.mul v41 v94 rfl
  have v96 : B.Cell (digits [15,16,5,17]) false 7787 := B.inv v41 rfl
  have v97 : B.Cell (digits [16,5,17,15]) false 11329 := charged B (digits [16,5,17]) v96 rfl (by decide +kernel)
  have v98 : B.Cell (digits [15,1,16,5,17,15,0,14]) false 11445 := charged B (digits [15,1]) v97 rfl (by decide +kernel)
  have v99 : B.Cell (digits [16,4,6,5,17,15,0,14]) false 23705 := B.mul v95 v98 rfl
  have v100 : B.Cell (digits [15,1,14,16,7,17,1,15,0,14]) false 6789 := charged B (digits [15,1,14])
        v86 rfl (by decide +kernel)
  have v101 : B.Cell (digits [16,4,6,5,7,17,1,15,0,14]) false 30494 := B.mul v99 v100 rfl
  have v102 : B.Cell (digits [4,12,5,39]) false 7856 := by
    apply (good _ _).mpr
    change R 7856 ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 19)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c18
  have v103 : B.Cell (digits [12,14,13,15]) false 612 := by
    apply (good _ _).mpr
    change R 612 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c20
  have v104 : B.Cell (digits [14,12,15,13]) false 612 := B.inv v103 rfl
  have v105 : B.Cell (digits [12,14,39]) false 404 := by
    apply (good _ _).mpr
    change R 404 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c29
  have v106 : B.Cell (digits [14,12,39]) false 1016 := B.mul v104 v105 rfl
  have v107 : B.Cell (digits [38,13,15]) false 1016 := B.inv v106 rfl
  have v108 : B.Cell (digits [4,12,5,13,15]) false 8872 := B.mul v102 v107 rfl
  have v109 : B.Cell (digits [14,12,4,13,5]) false 8872 := B.inv v108 rfl
  have v110 : B.Cell (digits [12,4,13,5,14]) false 12092 := charged B (digits [12,4,13,5]) v109 rfl (by decide +kernel)
  have v111 : B.Cell (digits [14,0,12,4,13,5,14,1,15]) false 12208 := charged B (digits [14,0]) v110 rfl (by decide +kernel)
  have v112 : B.Cell (digits [4,12,5,13,0,12,4,13,5,14,1,15]) false 21080 := B.mul v108 v111 rfl
  have v113 : B.Cell (digits [14,0,15,4,12,5,13,1,12,4,13,5]) false 21080 := B.inv v112 rfl
  have v114 : B.Cell (digits [0,12,1,13]) false 700 := B.inv v58 rfl
  have v115 : B.Cell (digits [4,0,12,1,13,5]) false 2242 := charged B (digits [4]) v114 rfl (by decide +kernel)
  have v116 : B.Cell (digits [0,4,12,1,13,5]) false 131040 := B.mul v61 v115 rfl
  have v117 : B.Cell (digits [0,5,1,4]) false 130456 := charged B (digits [0,5,1]) v60 rfl (by decide +kernel)
  have v118 : B.Cell (digits [4,12,0,5,1,4,13,5]) false 132066 := charged B (digits [4,12]) v117 rfl (by decide +kernel)
  have v119 : B.Cell (digits [0,4,12,5,1,4,13,5]) false 263106 := B.mul v116 v118 rfl
  have v120 : B.Cell (digits [0,13,1,12]) false 884 := charged B (digits [0,13,1]) v58 rfl (by decide +kernel)
  have v121 : B.Cell (digits [4,12,5,0,13,1,12,4,13,5]) false 4036 := charged B (digits [4,12,5])
        v120 rfl (by decide +kernel)
  have v122 : B.Cell (digits [0,4,12,5,13,1,12,4,13,5]) false 267142 := B.mul v119 v121 rfl
  have v123 : B.Cell (digits [4,12,5,13,0,12,4,13,5,1]) false 267142 := B.inv v122 rfl
  have v124 : B.Cell (digits [14,0,15,1]) false 288222 := B.mul v113 v123 rfl
  have v125 : B.Cell (digits [15,1,14,0]) false 288338 := charged B (digits [1,15]) v124 rfl (by decide +kernel)
  have v126 : B.Cell (digits [16,4,6,5,7,17]) false 318832 := B.mul v101 v125 rfl
  have v127 : B.Cell (digits [4,6,5,7]) false 319832 := charged B (digits [17]) v126 rfl (by decide +kernel)
  have v128 : B.Cell (digits [6,4,7,5]) false 319832 := B.inv v127 rfl
  have v129 : B.Cell (digits [5,6,4,7]) false 321374 := charged B (digits [5]) v128 rfl (by decide +kernel)
  have v130 : B.Cell (digits [21,5,6,4,7,20]) false 321432 := charged B (digits [21]) v129 rfl (by decide +kernel)
  have v131 : B.Cell (digits [21,5,2,6,3,4,7,20]) false 401368 := B.mul v93 v130 rfl
  have v132 : B.Cell (digits [20,8,21,7]) false 803 := by
    apply (good _ _).mpr
    change R 803 ((X 10) * ((X 4) * ((X 10)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c1
  have v133 : B.Cell (digits [6,20,9,21]) false 803 := B.inv v132 rfl
  have v134 : B.Cell (digits [21,6,20,9]) false 861 := charged B (digits [21]) v133 rfl (by decide +kernel)
  have v135 : B.Cell (digits [21,5,2,6,3,4,20,9]) false 402229 := B.mul v131 v134 rfl
  have v136 : B.Cell (digits [18,21,5,2,6,3,4,20,9,19]) false 402287 := charged B (digits [18]) v135 rfl (by decide +kernel)
  have v137 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,9,19]) false 405789 := B.mul v75 v136 rfl
  have v138 : B.Cell (digits [18,8,19,9]) false 768 := by
    apply (good _ _).mpr
    change R 768 ((X 9) * ((X 4) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c13
  have v139 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 406557 := B.mul v137 v138 rfl
  have v140 : B.Cell (digits []) false 0 := B.refl rfl
  have v141 : B.Cell (digits
        [18,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19]) false 11039 := charged B
        (digits [18]) v26 rfl (by decide +kernel)
  have v142 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,3,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 12863 := charged B (digits
        [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19]) v30 rfl (by decide +kernel)
  have v143 : B.Cell (digits
        [18,2,19,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 23902 := B.mul v141 v142 rfl
  have v144 : B.Cell (digits [32,32,32,18,32,19,33,33,33,33]) false 864 := charged B (digits
        [32,32,32]) v6 rfl (by decide +kernel)
  have v145 : B.Cell (digits [18,32,32,32,32,19,33,33,33,33]) false 3108 := B.mul v10 v144 rfl
  have v146 : B.Cell (digits [32,32,32,32,18,32,19,33,33,33,33,33]) false 922 := charged B (digits
        [32,32,32,32]) v6 rfl (by decide +kernel)
  have v147 : B.Cell (digits [18,32,32,32,32,32,19,33,33,33,33,33]) false 4030 := B.mul v145
        v146 rfl
  have v148 : B.Cell (digits [32,32,32,32,32,18,32,19,33,33,33,33,33,33]) false 980 := charged B
        (digits [32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v149 : B.Cell (digits [18,32,32,32,32,32,32,19,33,33,33,33,33,33]) false 5010 := B.mul
        v147 v148 rfl
  have v150 : B.Cell (digits [32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33]) false 1038 :=
        charged B (digits [32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v151 : B.Cell (digits [18,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33]) false 6048 :=
        B.mul v149 v150 rfl
  have v152 : B.Cell (digits [32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33]) false 1096
        := charged B (digits [32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v153 : B.Cell (digits [18,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33]) false 7144
        := B.mul v151 v152 rfl
  have v154 : B.Cell (digits [32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33])
        false 1154 := charged B (digits [32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v155 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33])
        false 8298 := B.mul v153 v154 rfl
  have v156 : B.Cell (digits
        [32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,33]) false 1212 := charged B
        (digits [32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v157 : B.Cell (digits
        [18,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,33]) false 9510 := B.mul
        v155 v156 rfl
  have v158 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 1270 := charged B (digits [32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v159 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 10780 := B.mul v157 v158 rfl
  have v160 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 1328 := charged B (digits [32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v161 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 12108 := B.mul v159 v160 rfl
  have v162 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 1386 := charged B (digits [32,32,32,32,32,32,32,32,32,32,32,32])
        v6 rfl (by decide +kernel)
  have v163 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 13494 := B.mul v161 v162 rfl
  have v164 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 1444 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v165 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 14938 := B.mul v163 v164 rfl
  have v166 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 1502 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v167 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 16440 := B.mul v165 v166 rfl
  have v168 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 1560 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v169 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 18000 := B.mul v167 v168 rfl
  have v170 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 1618 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v171 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 19618 := B.mul v169 v170 rfl
  have v172 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 1676 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v173 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 21294 := B.mul v171 v172 rfl
  have v174 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 1734 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl (by decide +kernel)
  have v175 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 23028 := B.mul v173 v174
        rfl
  have v176 : B.Cell (digits [18,2,19,3]) false 46930 := B.mul v143 v175 rfl
  have v177 : B.Cell (digits [18,1,19,0]) false 4494 := charged B (digits [18,1,19]) v12 rfl (by decide +kernel)
  have v178 : B.Cell (digits [2,18,1,19,0,3]) false 5158 := charged B (digits [2]) v177 rfl (by decide +kernel)
  have v179 : B.Cell (digits [18,2,1,19,0,3]) false 52088 := B.mul v176 v178 rfl
  have v180 : B.Cell (digits [2,1,18,1,19,0,0,3]) false 5216 := charged B (digits [2,1]) v177 rfl (by decide +kernel)
  have v181 : B.Cell (digits [18,2,1,1,19,0,0,3]) false 57304 := B.mul v179 v180 rfl
  have v182 : B.Cell (digits [2,1,1,18,1,19,0,0,0,3]) false 5274 := charged B (digits [2,1,1]) v177 rfl (by decide +kernel)
  have v183 : B.Cell (digits [18,2,1,1,1,19,0,0,0,3]) false 62578 := B.mul v181 v182 rfl
  have v184 : B.Cell (digits [2,1,1,1,18,1,19,0,0,0,0,3]) false 5332 := charged B (digits [2,1,1,1])
        v177 rfl (by decide +kernel)
  have v185 : B.Cell (digits [18,2,1,1,1,1,19,0,0,0,0,3]) false 67910 := B.mul v183 v184 rfl
  have v186 : B.Cell (digits [2,1,1,1,1,18,1,19,0,0,0,0,0,3]) false 5390 := charged B (digits
        [2,1,1,1,1]) v177 rfl (by decide +kernel)
  have v187 : B.Cell (digits [18,2,1,1,1,1,1,19,0,0,0,0,0,3]) false 73300 := B.mul v185 v186 rfl
  have v188 : B.Cell (digits [2,1,1,1,1,1,18,1,19,0,0,0,0,0,0,3]) false 5448 := charged B (digits
        [2,1,1,1,1,1]) v177 rfl (by decide +kernel)
  have v189 : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 78748 := B.mul v187 v188 rfl
  have v190 : B.Cell (digits [2,1,1,1,1,1,1,18,0,0,0,0,0,0,3,19]) false 78748 := B.inv v189 rfl
  have v191 : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 78806 := charged B (digits
        [19]) v190 rfl (by decide +kernel)
  have v192 : B.Cell (digits [2,8,3,11]) false 4175 := by
    apply (good _ _).mpr
    change R 4175 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c4
  have v193 : B.Cell (digits [1,2,1,3,0,0]) false 28118 := charged B (digits [1]) v55 rfl (by decide +kernel)
  have v194 : B.Cell (digits [2,1,1,3,0,0]) false 56178 := B.mul v55 v193 rfl
  have v195 : B.Cell (digits [1,1,2,1,3,0,0,0]) false 28176 := charged B (digits [1,1]) v55 rfl (by decide +kernel)
  have v196 : B.Cell (digits [2,1,1,1,3,0,0,0]) false 84354 := B.mul v194 v195 rfl
  have v197 : B.Cell (digits [1,1,1,2,1,3,0,0,0,0]) false 28234 := charged B (digits [1,1,1]) v55 rfl (by decide +kernel)
  have v198 : B.Cell (digits [2,1,1,1,1,3,0,0,0,0]) false 112588 := B.mul v196 v197 rfl
  have v199 : B.Cell (digits [1,1,1,1,2,1,3,0,0,0,0,0]) false 28292 := charged B (digits [1,1,1,1])
        v55 rfl (by decide +kernel)
  have v200 : B.Cell (digits [2,1,1,1,1,1,3,0,0,0,0,0]) false 140880 := B.mul v198 v199 rfl
  have v201 : B.Cell (digits [1,1,1,1,1,2,1,3,0,0,0,0,0,0]) false 28350 := charged B (digits
        [1,1,1,1,1]) v55 rfl (by decide +kernel)
  have v202 : B.Cell (digits [2,1,1,1,1,1,1,3,0,0,0,0,0,0]) false 169230 := B.mul v200 v201 rfl
  have v203 : B.Cell (digits [1,1,1,1,1,1,2,0,0,0,0,0,0,3]) false 169230 := B.inv v202 rfl
  have v204 : B.Cell (digits [2,1,1,1,1,1,1,2,0,0,0,0,0,0,3,3]) false 169894 := charged B (digits
        [2]) v203 rfl (by decide +kernel)
  have v205 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,3,0,0,0,0,0,0]) false 169578
        := charged B (digits [1,1,1,1,1,1]) v203 rfl (by decide +kernel)
  have v206 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3]) false 338808
        := B.mul v205 v203 rfl
  have v207 : B.Cell (digits [2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 340136 := charged B (digits [2,2]) v206 rfl (by decide +kernel)
  have v208 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 510030 := B.mul v204 v207 rfl
  have v210 : B.Cell (digits [32,32,32,32,32,32,0,0,33,33,33,33,33,33,33,33,33,33,33,33]) false
        2192 := charged B (digits [32,32,32,32,32,32]) v20 rfl (by decide +kernel)
  have v211 : B.Cell (digits [0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33]) false 4036 := B.mul
        v20 v210 rfl
  have v212 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,0,0,0,0,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 4732 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32]) v211 rfl (by decide +kernel)
  have v213 : B.Cell (digits
        [0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33]) false 8768 := B.mul v211 v212 rfl
  have v214 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 2227 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32]) v1 rfl (by decide +kernel)
  have v215 : B.Cell (digits [0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33]) false 10995 := B.mul v213 v214 rfl
  have v216 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 12561 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32]) v215 rfl (by decide +kernel)
  have v217 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 23556 := B.mul v215 v216 rfl
  have v218 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33]) false 3967 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32]) v1 rfl (by decide +kernel)
  have v219 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 27523 := B.mul v217 v218 rfl
  have v220 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,2,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 12083 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v26 rfl (by decide +kernel)
  have v221 : B.Cell (digits
        [2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 23064 := B.mul v26 v220 rfl
  have v222 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,2,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 13185 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v26 rfl (by decide +kernel)
  have v223 : B.Cell (digits [2,2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 36249 := B.mul v221 v222
        rfl
  have v224 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3,3,3]) false 36249 := B.inv v223 rfl
  have v230 : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 169578 := charged B (digits
        [0,0,0,0,0,0]) v202 rfl (by decide +kernel)
  have v231 : B.Cell (digits [4,8,5,9]) false 8020 := by
    apply (good _ _).mpr
    change R 8020 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c21
  have v232 : B.Cell (digits [5,10,4,27]) false 8398 := by
    apply (good _ _).mpr
    change R 8398 ((X 2)⁻¹ * ((X 5) * ((X 2) * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c25
  have v233 : B.Cell (digits [26,5,11,4]) false 8398 := B.inv v232 rfl
  have v234 : B.Cell (digits [4,26,5,11]) false 9940 := charged B (digits [4]) v233 rfl (by decide +kernel)
  have v235 : B.Cell (digits [8,4,26,5,11,9]) false 10008 := charged B (digits [8]) v234 rfl (by decide +kernel)
  have v236 : B.Cell (digits [4,8,26,5,11,9]) false 18028 := B.mul v231 v235 rfl
  have v237 : B.Cell (digits [8,4,9,5]) false 8020 := B.inv v231 rfl
  have v238 : B.Cell (digits [4,9,5,8]) false 11172 := charged B (digits [4,9,5]) v237 rfl (by decide +kernel)
  have v239 : B.Cell (digits [8,10,4,9,5,8,11,9]) false 11904 := charged B (digits [8,10]) v238 rfl (by decide +kernel)
  have v240 : B.Cell (digits [4,8,26,9,5,8,11,9]) false 29932 := B.mul v236 v239 rfl
  have v241 : B.Cell (digits [10,4,27,5]) false 9940 := B.inv v234 rfl
  have v242 : B.Cell (digits [4,27,5,10]) false 13224 := charged B (digits [4,27,5]) v241 rfl (by decide +kernel)
  have v243 : B.Cell (digits [8,10,9,4,27,5,10,8,11,9]) false 14024 := charged B (digits [8,10,9])
        v242 rfl (by decide +kernel)
  have v244 : B.Cell (digits [4,8,26,9,27,5,10,8,11,9]) false 43956 := B.mul v240 v243 rfl
  have v245 : B.Cell (digits [8,10,9,11,4,26,8,27,9,5]) false 43956 := B.inv v244 rfl
  have v246 : B.Cell (digits [8,26,9,27]) false 1388 := by
    apply (good _ _).mpr
    change R 1388 ((X 4) * ((X 13) * ((X 4)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c6
  have v247 : B.Cell (digits [4,8,26,9,27,5]) false 2930 := charged B (digits [4]) v246 rfl (by decide +kernel)
  have v248 : B.Cell (digits [8,10,9,11]) false 46886 := B.mul v245 v247 rfl
  have v249 : B.Cell (digits [21,5,2,8,3,11,4,20]) false 5775 := charged B (digits [21,5]) v192 rfl (by decide +kernel)
  have v250 : B.Cell (digits [21,5,10,4,27,20]) false 8456 := charged B (digits [21]) v232 rfl (by decide +kernel)
  have v251 : B.Cell (digits [21,5,2,8,3,4,27,20]) false 14231 := B.mul v249 v250 rfl
  have v252 : B.Cell (digits [20,0,21,27]) false 647 := by
    apply (good _ _).mpr
    change R 647 ((X 10) * ((X 0) * ((X 10)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c2
  have v253 : B.Cell (digits [26,20,1,21]) false 647 := B.inv v252 rfl
  have v254 : B.Cell (digits [21,26,20,1]) false 705 := charged B (digits [21]) v253 rfl (by decide +kernel)
  have v255 : B.Cell (digits [21,5,2,8,3,4,20,1]) false 14936 := B.mul v251 v254 rfl
  have v256 : B.Cell (digits [0,21,5,2,0,3,4,20,7,1]) false 159865 := charged B (digits [0]) v68 rfl (by decide +kernel)
  have v257 : B.Cell (digits [21,5,2,8,0,3,4,20,7,1]) false 174801 := B.mul v255 v256 rfl
  have v258 : B.Cell (digits [0,21,5,2,9,3,4,20]) false 14936 := B.inv v255 rfl
  have v259 : B.Cell (digits [21,5,2,9,3,4,20,0]) false 19532 := charged B (digits [21,5,2,9,3,4,20])
        v258 rfl (by decide +kernel)
  have v260 : B.Cell (digits [0,6,21,5,2,9,3,4,20,0,7,1]) false 19790 := charged B (digits [0,6])
        v259 rfl (by decide +kernel)
  have v261 : B.Cell (digits [21,5,2,8,0,9,3,4,20,0,7,1]) false 194591 := B.mul v257 v260 rfl
  have v262 : B.Cell (digits [6,21,5,2,1,3,4,20]) false 159807 := B.inv v68 rfl
  have v263 : B.Cell (digits [21,5,2,1,3,4,20,6]) false 164393 := charged B (digits
        [21,5,2,1,3,4,20]) v262 rfl (by decide +kernel)
  have v264 : B.Cell (digits [0,6,1,21,5,2,1,3,4,20,6,0,7,1]) false 164709 := charged B (digits
        [0,6,1]) v263 rfl (by decide +kernel)
  have v265 : B.Cell (digits [21,5,2,8,0,9,1,3,4,20,6,0,7,1]) false 359300 := B.mul v261 v264 rfl
  have v266 : B.Cell (digits [0,6,1,7,21,5,2,0,8,1,9,3,4,20]) false 359300 := B.inv v265 rfl
  have v267 : B.Cell (digits [0,8,1,37]) false 569 := by
    apply (good _ _).mpr
    change R 569 ((X 0) * ((X 4) * ((X 0)⁻¹ * ((X 18)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c10
  have v268 : B.Cell (digits [23,8,37]) false 752 := by
    apply (good _ _).mpr
    change R 752 ((X 11)⁻¹ * ((X 4) * ((X 18)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c28
  have v269 : B.Cell (digits [36,9,22]) false 752 := B.inv v268 rfl
  have v270 : B.Cell (digits [0,8,1,9,22]) false 1321 := B.mul v267 v269 rfl
  have v271 : B.Cell (digits [23,8,0,9,1]) false 1321 := B.inv v270 rfl
  have v272 : B.Cell (digits [8,0,9,1,23]) false 1573 := charged B (digits [8,0,9,1]) v271 rfl (by decide +kernel)
  have v273 : B.Cell (digits [21,5,2,8,0,9,1,23,3,4,20]) false 3837 := charged B (digits [21,5,2])
        v272 rfl (by decide +kernel)
  have v274 : B.Cell (digits [0,6,1,7,21,5,2,23,3,4,20]) false 363137 := B.mul v266 v273 rfl
  have v275 : B.Cell (digits [21,5,2,22,3,4,20,0,21,5,2,9,23,3,4,20]) false 19604 := charged B
        (digits [21,5,2,22,3,4,20]) v258 rfl (by decide +kernel)
  have v276 : B.Cell (digits [0,6,1,7,0,21,5,2,9,23,3,4,20]) false 382741 := B.mul v274 v275 rfl
  have v277 : B.Cell (digits [21,5,2,22,3,4,20,6,0,7,1]) false 363137 := B.inv v274 rfl
  have v278 : B.Cell (digits [6,0,7,1,21,5,2,22,3,4,20]) false 363653 := charged B (digits [6,0,7,1])
        v277 rfl (by decide +kernel)
  have v279 : B.Cell (digits [21,5,2,22,8,3,4,20,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 368389 :=
        charged B (digits [21,5,2,22,8,3,4,20]) v278 rfl (by decide +kernel)
  have v280 : B.Cell (digits [0,6,1,7,0,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 751130 := B.mul
        v276 v279 rfl
  have v281 : B.Cell (digits [1,21,5,2,8,3,4,20]) false 14994 := charged B (digits [1]) v255 rfl (by decide +kernel)
  have v282 : B.Cell (digits [21,5,2,22,8,23,3,4,20,1,21,5,2,8,22,9,23,3,4,20]) false 19870 :=
        charged B (digits [21,5,2,22,8,23,3,4,20]) v281 rfl (by decide +kernel)
  have v283 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1,21,5,2,8,22,9,23,3,4,20]) false 771000 :=
        B.mul v280 v282 rfl
  have v284 : B.Cell (digits [23,8,22,9]) false 852 := by
    apply (good _ _).mpr
    change R 852 ((X 11)⁻¹ * ((X 4) * ((X 11) * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c11
  have v285 : B.Cell (digits [8,23,9,22]) false 852 := B.inv v284 rfl
  have v286 : B.Cell (digits [22,8,23,9]) false 992 := charged B (digits [22]) v285 rfl (by decide +kernel)
  have v287 : B.Cell (digits [21,5,2,22,8,23,9,3,4,20]) false 3256 := charged B (digits [21,5,2])
        v286 rfl (by decide +kernel)
  have v288 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1]) false 774256 := B.mul v283 v287 rfl
  have v289 : B.Cell (digits [0,0,6,1,7,1,6,0,7,1]) false 774256 := B.inv v288 rfl
  have v290 : B.Cell (digits [6,0,7,0,6,1,7,1]) false 774772 := charged B (digits [6,0,7,1]) v289 rfl (by decide +kernel)
  have v291 : B.Cell (digits [21,5,2,22,3,4,20,6,21,5,2,1,23,3,4,20]) false 164475 := charged B
        (digits [21,5,2,22,3,4,20]) v262 rfl (by decide +kernel)
  have v292 : B.Cell (digits [0,6,1,21,5,2,1,23,3,4,20]) false 527612 := B.mul v274 v291 rfl
  have v293 : B.Cell (digits [21,5,2,22,0,3,4,20,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 368379 :=
        charged B (digits [21,5,2,22,0,3,4,20]) v278 rfl (by decide +kernel)
  have v294 : B.Cell (digits [0,6,1,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 895991 := B.mul v292
        v293 rfl
  have v295 : B.Cell (digits [7,21,5,2,0,3,4,20]) false 160007 := charged B (digits [7]) v68 rfl (by decide +kernel)
  have v296 : B.Cell (digits [21,5,2,22,0,23,3,4,20,7,21,5,2,0,22,1,23,3,4,20]) false 164873 :=
        charged B (digits [21,5,2,22,0,23,3,4,20]) v295 rfl (by decide +kernel)
  have v297 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,22,1,23,3,4,20]) false 1060864 := B.mul
        v294 v296 rfl
  have v298 : B.Cell (digits [23,0,8,0,9,1,23,1,22]) false 1771 := charged B (digits [23,0]) v272 rfl (by decide +kernel)
  have v299 : B.Cell (digits [0,8,1,9,0,8,0,9,1,23,1,22]) false 3092 := B.mul v270 v298 rfl
  have v300 : B.Cell (digits [23,0,22,0,8,1,9,1,8,0,9,1]) false 3092 := B.inv v299 rfl
  have v301 : B.Cell (digits [3,4,20,6,21,1,5,2]) false 3283 := charged B (digits [3,4]) v65 rfl (by decide +kernel)
  have v302 : B.Cell (digits [3,4,0,5,1,2]) false 129462 := charged B (digits [3]) v60 rfl (by decide +kernel)
  have v303 : B.Cell (digits [3,4,20,6,21,5,1,2]) false 132745 := B.mul v301 v302 rfl
  have v304 : B.Cell (digits [0,3,1,2]) false 27338 := charged B (digits [3]) v33 rfl (by decide +kernel)
  have v305 : B.Cell (digits [3,0,2,1]) false 27338 := B.inv v304 rfl
  have v306 : B.Cell (digits [3,4,20,6,21,5,2,1]) false 160083 := B.mul v303 v305 rfl
  have v307 : B.Cell (digits [0,3,4,20,7,21,5,2]) false 160083 := B.inv v306 rfl
  have v308 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,7,17,21,5,2]) false 165611 := charged B
        (digits [3,4,20,16,21,5,2]) v307 rfl (by decide +kernel)
  have v309 : B.Cell (digits [3,4,20,16,6,17,0,21,5,2]) false 6679 := charged B (digits [3,4,20]) v79 rfl (by decide +kernel)
  have v310 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,0,21,5,2]) false 172290 := B.mul v308
        v309 rfl
  have v311 : B.Cell (digits [3,4,20,0,21,27,5,2]) false 2853 := charged B (digits [3,4]) v252 rfl (by decide +kernel)
  have v312 : B.Cell (digits [3,4,26,5,11,2]) false 10604 := charged B (digits [3,4]) v233 rfl (by decide +kernel)
  have v313 : B.Cell (digits [3,4,20,0,21,5,11,2]) false 13457 := B.mul v311 v312 rfl
  have v314 : B.Cell (digits [10,2,9,3]) false 4175 := B.inv v192 rfl
  have v315 : B.Cell (digits [3,10,2,9]) false 4839 := charged B (digits [3]) v314 rfl (by decide +kernel)
  have v316 : B.Cell (digits [3,4,20,0,21,5,2,9]) false 18296 := B.mul v313 v315 rfl
  have v317 : B.Cell (digits [8,3,4,20,1,21,5,2]) false 18296 := B.inv v316 rfl
  have v318 : B.Cell (digits [3,4,20,1,21,5,2,8]) false 22882 := charged B (digits [3,4,20,1,21,5,2])
        v317 rfl (by decide +kernel)
  have v319 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,21,5,2,8]) false 195172 := B.mul v310
        v318 rfl
  have v320 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,1,17,21,5,2]) false 23824 := charged B
        (digits [3,4,20,16,21,5,2]) v317 rfl (by decide +kernel)
  have v321 : B.Cell (digits [3,4,20,16,0,17,6,21,5,2]) false 54769 := charged B (digits [3,4,20])
        v89 rfl (by decide +kernel)
  have v322 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,6,21,5,2]) false 78593 := B.mul v320
        v321 rfl
  have v323 : B.Cell (digits [3,4,20,7,21,5,2,0]) false 164811 := charged B (digits
        [3,4,20,7,21,5,2]) v307 rfl (by decide +kernel)
  have v324 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,0]) false 243404 := B.mul v322
        v323 rfl
  have v325 : B.Cell (digits [9,3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,0,8]) false 243472 := charged B
        (digits [9]) v324 rfl (by decide +kernel)
  have v326 : B.Cell (digits [3,4,20,16,21,5,2,0,8,3,4,20,17,21,5,2,0,8]) false 438644 := B.mul
        v319 v325 rfl
  have v327 : B.Cell (digits [9,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) false 195172 := B.inv v319 rfl
  have v328 : B.Cell (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,9]) false 206286 := charged B
        (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) v327 rfl (by decide +kernel)
  have v329 : B.Cell (digits [9,1,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,9,0,8]) false 206412 :=
        charged B (digits [9,1]) v328 rfl (by decide +kernel)
  have v330 : B.Cell (digits [3,4,20,16,21,5,2,0,8,1,3,4,20,17,21,5,2,9,0,8]) false 645056 :=
        B.mul v326 v329 rfl
  have v331 : B.Cell (digits [1,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) false 243404 := B.inv v324 rfl
  have v332 : B.Cell (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,1]) false 254528 := charged B
        (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) v331 rfl (by decide +kernel)
  have v333 : B.Cell (digits [9,1,8,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,1,9,0,8]) false 254722 :=
        charged B (digits [9,1,8]) v332 rfl (by decide +kernel)
  have v334 : B.Cell (digits [3,4,20,16,21,5,2,0,8,1,9,3,4,20,17,21,5,2,1,9,0,8]) false 899778
        := B.mul v330 v333 rfl
  have v335 : B.Cell (digits [9,1,8,0,3,4,20,16,21,5,2,8,0,9,1,3,4,20,17,21,5,2]) false 899778
        := B.inv v334 rfl
  have v336 : B.Cell (digits [3,4,20,16,21,5,2,8,0,9,1,3,4,20,17,21,5,2,9,1,8,0]) false 911086
        := charged B (digits [3,4,20,16,21,5,2,8,0,9,1,3,4,20,17,21,5,2]) v335 rfl (by decide +kernel)
  have v337 : B.Cell (digits [9,1,8,3,4,20,16,21,5,2,8,0,9,1,3,4,20,17,21,5,2,9,1,8,0,9,0,8])
        false 911280 := charged B (digits [9,1,8]) v336 rfl (by decide +kernel)
  have v338 : B.Cell (digits [3,4,20,16,21,5,2,0,8,1,8,0,9,1,3,4,20,17,21,5,2,9,1,8,0,9,0,8])
        false 1556336 := B.mul v330 v337 rfl
  have v339 : B.Cell (digits
        [9,1,8,1,9,0,8,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,1,9,1,8,0,9,0,8]) false 254974 :=
        charged B (digits [9,1,8,1,9,0,8]) v332 rfl (by decide +kernel)
  have v340 : B.Cell (digits
        [3,4,20,16,21,5,2,0,8,1,8,0,9,1,9,3,4,20,17,21,5,2,1,9,1,8,0,9,0,8]) false 1811310 :=
        B.mul v338 v339 rfl
  have v341 : B.Cell (digits
        [9,1,8,1,9,0,8,0,3,4,20,16,21,5,2,8,0,8,1,9,0,9,1,3,4,20,17,21,5,2]) false 1811310 :=
        B.inv v340 rfl
  have v342 : B.Cell (digits [23,8,8,0,9,1,23,9,22]) false 1781 := charged B (digits [23,8]) v272 rfl (by decide +kernel)
  have v343 : B.Cell (digits [0,8,1,8,0,9,1,23,9,22]) false 3102 := B.mul v270 v342 rfl
  have v344 : B.Cell (digits [0,8,1,8,0,9,1,9]) false 3954 := B.mul v343 v284 rfl
  have v345 : B.Cell (digits [3,4,20,16,21,5,2,0,8,1,8,0,9,1,9,3,4,20,17,21,5,2]) false 9482 :=
        charged B (digits [3,4,20,16,21,5,2]) v344 rfl (by decide +kernel)
  have v346 : B.Cell (digits [9,1,8,1,9,0,8,0]) false 1820792 := B.mul v341 v345 rfl
  have v347 : B.Cell (digits [1,9,1,8,0,9,0,8]) false 1820792 := B.inv v346 rfl
  have v348 : B.Cell (digits [8,0,9,0,8,1,9,1]) false 1820976 := charged B (digits [0,8,0]) v347 rfl (by decide +kernel)
  have v349 : B.Cell (digits [0,8,0,9,1,8,1,9]) false 1820976 := B.inv v348 rfl
  have v350 : B.Cell (digits [0,8,1,9,0,8,0,9,1,1]) false 1821228 := charged B (digits [0,8,1,9])
        v349 rfl (by decide +kernel)
  have v351 : B.Cell (digits [23,0,22,1]) false 1824320 := B.mul v300 v350 rfl
  have v352 : B.Cell (digits [0,23,1,22]) false 1824320 := B.inv v351 rfl
  have v353 : B.Cell (digits [22,0,23,1]) false 1824460 := charged B (digits [22]) v352 rfl (by decide +kernel)
  have v354 : B.Cell (digits [21,5,2,22,0,23,1,3,4,20]) false 1826724 := charged B (digits [21,5,2])
        v353 rfl (by decide +kernel)
  have v355 : B.Cell (digits [0,6,1,6,0,7,1,7]) false 2887588 := B.mul v297 v354 rfl
  have v356 : B.Cell (digits [15,16,14,17,12,14]) false 4234 := charged B (digits [15]) v44 rfl (by decide +kernel)
  have v357 : B.Cell (digits [16,4,14,17,12,14]) false 12021 := B.mul v41 v356 rfl
  have v358 : B.Cell (digits [15,13,16,5,17,15,12,14]) false 11455 := charged B (digits [15,13]) v97 rfl (by decide +kernel)
  have v359 : B.Cell (digits [16,4,14,5,17,15,12,14]) false 23476 := B.mul v357 v358 rfl
  have v360 : B.Cell (digits [15,13,14,16,15,17,13,15,12,14]) false 6418 := charged B (digits
        [15,13,14]) v46 rfl (by decide +kernel)
  have v361 : B.Cell (digits [16,4,14,5,15,17,13,15,12,14]) false 29894 := B.mul v359 v360 rfl
  have v362 : B.Cell (digits [15,13,14,12]) false 738 := charged B (digits [15,13]) v104 rfl (by decide +kernel)
  have v363 : B.Cell (digits [16,4,14,5,15,17]) false 30632 := B.mul v361 v362 rfl
  have v364 : B.Cell (digits [4,14,5,15]) false 31632 := charged B (digits [17]) v363 rfl (by decide +kernel)
  have v365 : B.Cell (digits [15,4,14,5]) false 31690 := charged B (digits [15]) v364 rfl (by decide +kernel)
  have v366 : B.Cell (digits [16,12,2,5,3,17]) false 35721 := charged B (digits [16]) v50 rfl (by decide +kernel)
  have v367 : B.Cell (digits [16,2,17,17,17]) false 8747 := charged B (digits [16]) v36 rfl (by decide +kernel)
  have v368 : B.Cell (digits [16,2,17,3]) false 16494 := B.mul v367 v35 rfl
  have v369 : B.Cell (digits [2,16,3,17]) false 16494 := B.inv v368 rfl
  have v370 : B.Cell (digits [3,17,2,16]) false 18158 := charged B (digits [3,17]) v369 rfl (by decide +kernel)
  have v371 : B.Cell (digits [2,16,4,3,17,2,16,5,17,3]) false 21364 := charged B (digits [2,16,4])
        v370 rfl (by decide +kernel)
  have v372 : B.Cell (digits [16,2,4,3,17,2,16,5,17,3]) false 37858 := B.mul v368 v371 rfl
  have v373 : B.Cell (digits [16,12,17,2,16,5,17,3]) false 73579 := B.mul v366 v372 rfl
  have v374 : B.Cell (digits [2,16,4,17,14,3]) false 8451 := charged B (digits [2]) v41 rfl (by decide +kernel)
  have v375 : B.Cell (digits [16,12,17,2,14,3]) false 82030 := B.mul v373 v374 rfl
  have v376 : B.Cell (digits [15,16,12,17,2,14,3,14]) false 82088 := charged B (digits [15]) v375 rfl (by decide +kernel)
  have v377 : B.Cell (digits [16,4,12,17,2,14,3,14]) false 89875 := B.mul v41 v376 rfl
  have v378 : B.Cell (digits [15,2,15,3,16,5,17,15,2,14,3,14]) false 12773 := charged B (digits
        [15,2,15,3]) v97 rfl (by decide +kernel)
  have v379 : B.Cell (digits [16,4,12,5,17,15,2,14,3,14]) false 102648 := B.mul v377 v378 rfl
  have v380 : B.Cell (digits [2,15,3,16,13,17]) false 82030 := B.inv v375 rfl
  have v381 : B.Cell (digits [16,13,17,2,15,3]) false 84098 := charged B (digits [16,13,17]) v380 rfl (by decide +kernel)
  have v382 : B.Cell (digits [15,2,15,3,14,16,13,17,2,15,3,15,2,14,3,14]) false 85600 := charged B
        (digits [15,2,15,3,14]) v381 rfl (by decide +kernel)
  have v383 : B.Cell (digits [16,4,12,5,13,17,2,15,3,15,2,14,3,14]) false 188248 := B.mul v379
        v382 rfl
  have v384 : B.Cell (digits [15,2,15,3,14,2,14,3,16,12,4,13,5,17]) false 188248 := B.inv v383 rfl
  have v385 : B.Cell (digits [16,4,12,5,13,15,17]) false 9872 := charged B (digits [16]) v108 rfl (by decide +kernel)
  have v386 : B.Cell (digits [15,2,15,3,14,2,14,3,16,15,17]) false 198120 := B.mul v384 v385 rfl
  have v387 : B.Cell (digits [15,2,15,3,14,2,14,3,12]) false 202296 := B.mul v386 v44 rfl
  have v388 : B.Cell (digits [2,15,3,14,2,14,3,12,15]) false 202354 := charged B (digits [14]) v387 rfl (by decide +kernel)
  have v389 : B.Cell (digits [14,2,14,3,12,15,2,15,3]) false 203740 := charged B (digits [2,14,3])
        v388 rfl (by decide +kernel)
  have v390 : B.Cell (digits [13,16,12,17,2,14,3,12]) false 82098 := charged B (digits [13]) v375 rfl (by decide +kernel)
  have v391 : B.Cell (digits [16,14,12,17,2,14,3,12]) false 86274 := B.mul v44 v390 rfl
  have v392 : B.Cell (digits [13,2,15,3,16,15,17,13,2,14,3,12]) false 7688 := charged B (digits
        [13,2,15,3]) v46 rfl (by decide +kernel)
  have v393 : B.Cell (digits [16,14,12,15,17,13,2,14,3,12]) false 93962 := B.mul v391 v392 rfl
  have v394 : B.Cell (digits [13,2,15,3,12,16,13,17,2,15,3,13,2,14,3,12]) false 85620 := charged B
        (digits [13,2,15,3,12]) v381 rfl (by decide +kernel)
  have v395 : B.Cell (digits [16,14,12,15,13,17,2,15,3,13,2,14,3,12]) false 179582 := B.mul v393
        v394 rfl
  have v396 : B.Cell (digits [13,2,15,3,12,2,14,3,16,12,14,13,15,17]) false 179582 := B.inv v395 rfl
  have v397 : B.Cell (digits [16,14,12,15,13,17]) false 1612 := charged B (digits [16]) v104 rfl (by decide +kernel)
  have v398 : B.Cell (digits [13,2,15,3,12,2,14,3]) false 181194 := B.mul v396 v397 rfl
  have v399 : B.Cell (digits [2,15,3,13,2,14,3,12]) false 181194 := B.inv v398 rfl
  have v400 : B.Cell (digits [2,14,3,12,2,15,3,13]) false 182648 := charged B (digits [2,14,3,12])
        v399 rfl (by decide +kernel)
  have v401 : B.Cell (digits [12,2,14,3,13,2,15,3]) false 182648 := B.inv v400 rfl
  have v402 : B.Cell (digits [2,14,3,13,2,15,3,12]) false 185488 := charged B (digits
        [2,14,3,13,2,15,3]) v401 rfl (by decide +kernel)
  have v403 : B.Cell (digits [2,14,3,14,13,2,15,3,12,2,14,3,15,2,15,3]) false 188318 := charged B
        (digits [2,14,3,14,2,15,3]) v402 rfl (by decide +kernel)
  have v404 : B.Cell (digits [14,12,2,14,3,15,2,15,3]) false 392058 := B.mul v389 v403 rfl
  have v405 : B.Cell (digits [2,14,3,14,2,15,3,13,15]) false 392058 := B.inv v404 rfl
  have v406 : B.Cell (digits [2,14,3,14,2,15,3,39]) false 393074 := B.mul v405 v106 rfl
  have v407 : B.Cell (digits [12,8,13,9]) false 564 := by
    apply (good _ _).mpr
    change R 564 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c22
  have v408 : B.Cell (digits [8,18,9,19]) false 768 := B.inv v138 rfl
  have v409 : B.Cell (digits [19,8,18,9]) false 826 := charged B (digits [19]) v408 rfl (by decide +kernel)
  have v410 : B.Cell (digits [18,21,5,2,19,8,18,9,3,4,20,19]) false 3148 := charged B (digits
        [18,21,5,2]) v409 rfl (by decide +kernel)
  have v411 : B.Cell (digits [18,21,5,2,8,3,4,20,1,19]) false 14994 := charged B (digits [18]) v255 rfl (by decide +kernel)
  have v412 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,1,19]) false 18142 := B.mul v410 v411 rfl
  have v413 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,19,1]) false 22462 := B.mul v412 v11 rfl
  have v414 : B.Cell (digits [0,18,21,5,2,19,0,18,3,4,20,19,7,1]) false 167745 := charged B (digits
        [0]) v72 rfl (by decide +kernel)
  have v415 : B.Cell (digits [18,21,5,2,19,8,0,18,3,4,20,19,7,1]) false 190207 := B.mul v413 v414 rfl
  have v416 : B.Cell (digits [0,18,21,5,2,19,9,18,3,4,20,19]) false 22462 := B.inv v413 rfl
  have v417 : B.Cell (digits [18,21,5,2,19,9,18,3,4,20,19,0]) false 27290 := charged B (digits
        [18,21,5,2,19,9,18,3,4,20,19]) v416 rfl (by decide +kernel)
  have v418 : B.Cell (digits [0,6,18,21,5,2,19,9,18,3,4,20,19,0,7,1]) false 27548 := charged B
        (digits [0,6]) v417 rfl (by decide +kernel)
  have v419 : B.Cell (digits [18,21,5,2,19,8,0,9,18,3,4,20,19,0,7,1]) false 217755 := B.mul v415
        v418 rfl
  have v420 : B.Cell (digits [6,18,21,5,2,19,1,18,3,4,20,19]) false 167687 := B.inv v72 rfl
  have v421 : B.Cell (digits [18,21,5,2,19,1,18,3,4,20,19,6]) false 172505 := charged B (digits
        [18,21,5,2,19,1,18,3,4,20,19]) v420 rfl (by decide +kernel)
  have v422 : B.Cell (digits [0,6,1,18,21,5,2,19,1,18,3,4,20,19,6,0,7,1]) false 172821 := charged B
        (digits [0,6,1]) v421 rfl (by decide +kernel)
  have v423 : B.Cell (digits [18,21,5,2,19,8,0,9,1,18,3,4,20,19,6,0,7,1]) false 390576 := B.mul
        v419 v422 rfl
  have v424 : B.Cell (digits [0,6,1,7,18,21,5,2,19,0,8,1,9,18,3,4,20,19]) false 390576 := B.inv
        v423 rfl
  have v425 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,0,8,1,9]) false 392956 := charged B
        (digits [18,3,4,20,19]) v424 rfl (by decide +kernel)
  have v426 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 394529 := B.mul v425
        v272 rfl
  have v427 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,0,8,1,9]) false 361564 := charged B (digits
        [3,4,20]) v266 rfl (by decide +kernel)
  have v428 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 363137 := B.mul v427 v272 rfl
  have v429 : B.Cell (digits [6,4,26,5,11,7]) false 10140 := charged B (digits [6]) v234 rfl (by decide +kernel)
  have v430 : B.Cell (digits [4,6,26,5,11,7]) false 329972 := B.mul v127 v429 rfl
  have v431 : B.Cell (digits [4,7,5,6]) false 323116 := charged B (digits [4,7,5]) v128 rfl (by decide +kernel)
  have v432 : B.Cell (digits [6,10,4,7,5,6,11,7]) false 323980 := charged B (digits [6,10]) v431 rfl (by decide +kernel)
  have v433 : B.Cell (digits [4,6,26,7,5,6,11,7]) false 653952 := B.mul v430 v432 rfl
  have v434 : B.Cell (digits [6,10,7,4,27,5,10,6,11,7]) false 14288 := charged B (digits [6,10,7])
        v242 rfl (by decide +kernel)
  have v435 : B.Cell (digits [4,6,26,7,27,5,10,6,11,7]) false 668240 := B.mul v433 v434 rfl
  have v436 : B.Cell (digits [6,10,7,11,4,26,6,27,7,5]) false 668240 := B.inv v435 rfl
  have v437 : B.Cell (digits [6,20,0,21,27,7]) false 847 := charged B (digits [6]) v252 rfl (by decide +kernel)
  have v438 : B.Cell (digits [20,8,0,21,27,7]) false 1650 := B.mul v132 v437 rfl
  have v439 : B.Cell (digits [20,9,21,6]) false 987 := charged B (digits [20,9,21]) v133 rfl (by decide +kernel)
  have v440 : B.Cell (digits [6,26,20,9,21,6,27,7]) false 1387 := charged B (digits [6,26]) v439 rfl (by decide +kernel)
  have v441 : B.Cell (digits [20,8,0,9,21,6,27,7]) false 3037 := B.mul v438 v440 rfl
  have v442 : B.Cell (digits [20,1,21,26]) false 821 := charged B (digits [20,1,21]) v253 rfl (by decide +kernel)
  have v443 : B.Cell (digits [6,26,7,20,1,21,26,6,27,7]) false 1421 := charged B (digits [6,26,7])
        v442 rfl (by decide +kernel)
  have v444 : B.Cell (digits [20,8,0,9,1,21,26,6,27,7]) false 4458 := B.mul v441 v443 rfl
  have v445 : B.Cell (digits [6,26,7,27,20,0,8,1,9,21]) false 4458 := B.inv v444 rfl
  have v446 : B.Cell (digits [20,8,0,9,1,23,21]) false 1631 := charged B (digits [20]) v272 rfl (by decide +kernel)
  have v447 : B.Cell (digits [6,26,7,27,20,23,21]) false 6089 := B.mul v445 v446 rfl
  have v448 : B.Cell (digits [20,22,21,25]) false 608 := by
    apply (good _ _).mpr
    change R 608 ((X 10) * ((X 11) * ((X 10)⁻¹ * ((X 12)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c14
  have v449 : B.Cell (digits [6,26,7,27,25]) false 6697 := B.mul v447 v448 rfl
  have v450 : B.Cell (digits [4,6,26,7,27,25,5]) false 8239 := charged B (digits [4]) v449 rfl (by decide +kernel)
  have v451 : B.Cell (digits [6,10,7,11,4,25,5]) false 676479 := B.mul v436 v450 rfl
  have v452 : B.Cell (digits [22,0,8,1,9]) false 1573 := B.inv v272 rfl
  have v453 : B.Cell (digits [4,22,0,8,1,9,5]) false 3115 := charged B (digits [4]) v452 rfl (by decide +kernel)
  have v454 : B.Cell (digits [8,4,0,5,1,9]) false 128866 := charged B (digits [8]) v60 rfl (by decide +kernel)
  have v455 : B.Cell (digits [4,8,0,5,1,9]) false 136886 := B.mul v231 v454 rfl
  have v456 : B.Cell (digits [8,0,4,9,5,8,1,9]) false 11298 := charged B (digits [8,0]) v238 rfl (by decide +kernel)
  have v457 : B.Cell (digits [4,8,0,9,5,8,1,9]) false 148184 := B.mul v455 v456 rfl
  have v458 : B.Cell (digits [4,1,5,0]) false 131940 := charged B (digits [4,1,5]) v61 rfl (by decide +kernel)
  have v459 : B.Cell (digits [8,0,9,4,1,5,0,8,1,9]) false 132134 := charged B (digits [8,0,9]) v458 rfl (by decide +kernel)
  have v460 : B.Cell (digits [4,8,0,9,1,5,0,8,1,9]) false 280318 := B.mul v457 v459 rfl
  have v461 : B.Cell (digits [4,22,5,0,8,1,9]) false 283433 := B.mul v453 v460 rfl
  have v462 : B.Cell (digits [4,22,5,23]) false 285006 := B.mul v461 v272 rfl
  have v463 : B.Cell (digits [22,4,23,5]) false 285006 := B.inv v462 rfl
  have v464 : B.Cell (digits [23,4,22,5]) false 285146 := charged B (digits [23]) v462 rfl (by decide +kernel)
  have v465 : B.Cell (digits [4,22,24,5,23,4,22,25,23,5]) false 288566 := charged B (digits
        [4,22,24,5]) v464 rfl (by decide +kernel)
  have v466 : B.Cell (digits [22,4,24,5,23,4,22,25,23,5]) false 573572 := B.mul v463 v465 rfl
  have v467 : B.Cell (digits [23,25,11,29]) false 1953 := by
    apply (good _ _).mpr
    change R 1953 ((X 11)⁻¹ * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 14)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c23
  have v468 : B.Cell (digits [28,22,24]) false 1014 := by
    apply (good _ _).mpr
    change R 1014 ((X 14) * ((X 11) * ((X 12) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c24
  have v469 : B.Cell (digits [23,25,11,22,24]) false 2967 := B.mul v467 v468 rfl
  have v470 : B.Cell (digits [22,24,23,25,11]) false 3303 := charged B (digits [22,24]) v469 rfl (by decide +kernel)
  have v471 : B.Cell (digits [4,22,24,23,25,11,5]) false 4845 := charged B (digits [4]) v470 rfl (by decide +kernel)
  have v472 : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 578417 := B.mul v466 v471 rfl
  have v473 : B.Cell (digits [5,11,4,26]) false 12146 := charged B (digits [5,11,4]) v233 rfl (by decide +kernel)
  have v474 : B.Cell (digits [26,18,5,11,4,26,19,27]) false 12404 := charged B (digits [26,18]) v473 rfl (by decide +kernel)
  have v475 : B.Cell (digits [5,10,4,18,5,11,4,26,19,27]) false 20802 := B.mul v232 v474 rfl
  have v476 : B.Cell (digits [26,18,27,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false 21318 :=
        charged B (digits [26,18,27,19]) v475 rfl (by decide +kernel)
  have v477 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false
        42120 := B.mul v475 v476 rfl
  have v478 : B.Cell (digits [27,18,26,31]) false 1640 := by
    apply (good _ _).mpr
    change R 1640 ((X 13)⁻¹ * ((X 9) * ((X 13) * ((X 15)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c26
  have v479 : B.Cell (digits [30,19,27,18,26,31,18,31]) false 2174 := charged B (digits [30,19]) v478 rfl (by decide +kernel)
  have v480 : B.Cell (digits [27,18,26,19,27,18,26,31,18,31]) false 3814 := B.mul v478 v479 rfl
  have v481 : B.Cell (digits [30,19,30,19]) true 2662 := by
    apply (odd _ _).mpr
    change R 2662 ((X 15) * ((X 9)⁻¹ * ((X 15) * ((X 9)⁻¹ * (1))))) j
    simpa only [mul_assoc, mul_one] using h.c27
  have v482 : B.Cell (digits [27,18,26,19,27,18,26,19]) true 6476 := B.mul v480 v481 rfl
  have v483 : B.Cell (digits [18,27,19,26,18,27,19,26]) true 6476 := B.inv v482 rfl
  have v484 : B.Cell (digits [26,18,27,19,26,18,27,19]) true 6676 := charged B (digits [26]) v483 rfl (by decide +kernel)
  have v485 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,19]) true 48796 := B.mul v477
        v484 rfl
  have v486 : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 50338 := charged B
        (digits [4]) v485 rfl (by decide +kernel)
  have v487 : B.Cell (digits [4,18,5,10,4,19,5,11,4,18,5,10,4,19,5,11]) true 50338 := B.inv v486 rfl
  have v488 : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 54808 := charged B
        (digits [10,4,19,5,11]) v487 rfl (by decide +kernel)
  have v489 : B.Cell (digits [15,4,12,5,13]) false 8930 := charged B (digits [15]) v108 rfl (by decide +kernel)
  have v490 : B.Cell (digits [18,3,4,20,3,4,20,0,19,1,18,21,5,2,21,5,2,19]) false 8964 := charged B
        (digits [18,3,4,20,3,4,20,19]) v11 rfl (by decide +kernel)
  have v491 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,19,9]) false 24842 := charged B (digits
        [18,3,4,20,19]) v416 rfl (by decide +kernel)
  have v492 : B.Cell (digits [8,18,21,5,2,19,7,18,3,4,20,19]) false 406557 := B.inv v139 rfl
  have v493 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,21,5,2,19,7,18,3,4,20,19]) false 431399 :=
        B.mul v491 v492 rfl
  have v494 : B.Cell (digits [18,3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,19,7]) false 433779 := charged B
        (digits [18,3,4,20,19]) v493 rfl (by decide +kernel)
  have v495 : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 442743 := B.mul v490
        v494 rfl
  have v496 : B.Cell (digits [3,4,20,3,4,20,19,0,18,1,21,5,2,21,5,2]) false 8906 := charged B
        (digits [3,4,20,3,4,20]) v13 rfl (by decide +kernel)
  have v497 : B.Cell (digits [8,21,5,2,7,3,4,20]) false 402229 := B.inv v135 rfl
  have v498 : B.Cell (digits [3,4,20,0,21,5,2,21,5,2,7,3,4,20]) false 420525 := B.mul v316 v497 rfl
  have v499 : B.Cell (digits [3,4,20,3,4,20,0,21,5,2,21,5,2,7]) false 422789 := charged B (digits
        [3,4,20]) v498 rfl (by decide +kernel)
  have v500 : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 431695 := B.mul v496
        v499 rfl
  have v501 : B.Cell (digits [18,3,4,20,3,4,20,6,19,7,18,21,5,2,21,5,2,19]) false 5766 := charged B
        (digits [18,3,4,20,3,4,20,19]) v71 rfl (by decide +kernel)
  have v502 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,19,1]) false 170067 := charged B (digits
        [18,3,4,20,19]) v420 rfl (by decide +kernel)
  have v503 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,21,5,2,19,9,18,3,4,20,19]) false 192529 :=
        B.mul v502 v416 rfl
  have v504 : B.Cell (digits [18,3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,19,9]) false 194909 := charged B
        (digits [18,3,4,20,19]) v503 rfl (by decide +kernel)
  have v505 : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 200675 := B.mul v501
        v504 rfl
  have v506 : B.Cell (digits [3,4,20,3,4,20,19,6,18,7,21,5,2,21,5,2]) false 5708 := charged B (digits
        [3,4,20,3,4,20]) v74 rfl (by decide +kernel)
  have v507 : B.Cell (digits [3,4,20,6,21,5,2,21,5,2,9,3,4,20]) false 175019 := B.mul v306 v258 rfl
  have v508 : B.Cell (digits [3,4,20,3,4,20,6,21,5,2,21,5,2,9]) false 177283 := charged B (digits
        [3,4,20]) v507 rfl (by decide +kernel)
  have v509 : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 182991 := B.mul v506
        v508 rfl
  have v510 : B.Cell (digits [0,18,6,19,7,1]) false 1180 := charged B (digits [0]) v71 rfl (by decide +kernel)
  have v511 : B.Cell (digits [18,0,6,19,7,1]) false 5500 := B.mul v11 v510 rfl
  have v512 : B.Cell (digits [0,6,18,1,19,0,7,1]) false 4752 := charged B (digits [0,6]) v177 rfl (by decide +kernel)
  have v513 : B.Cell (digits [18,0,6,1,19,0,7,1]) false 10252 := B.mul v511 v512 rfl
  have v514 : B.Cell (digits [18,7,19,6]) false 1438 := charged B (digits [18,7,19]) v73 rfl (by decide +kernel)
  have v515 : B.Cell (digits [0,6,1,18,7,19,6,0,7,1]) false 1754 := charged B (digits [0,6,1]) v514 rfl (by decide +kernel)
  have v516 : B.Cell (digits [18,0,6,1,7,19,6,0,7,1]) false 12006 := B.mul v513 v515 rfl
  have v517 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,19,6,0,7,1,18,3,4,20,3,4,20,19]) false
        16650 := charged B (digits [18,21,5,2,21,5,2,19]) v516 rfl (by decide +kernel)
  have v518 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,19,7,18,3,4,20,19]) false 170067 :=
        charged B (digits [18,21,5,2,19]) v72 rfl (by decide +kernel)
  have v519 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,3,4,20,19,9]) false 576624 :=
        B.mul v518 v139 rfl
  have v520 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,19,9,18,3,4,20,19]) false 408937 :=
        charged B (digits [18,21,5,2,19]) v139 rfl (by decide +kernel)
  have v521 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1]) false 431399 := B.mul
        v520 v413 rfl
  have v522 : B.Cell (digits [8,18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1,9]) false 431467 :=
        charged B (digits [8]) v521 rfl (by decide +kernel)
  have v523 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,18,3,4,20,3,4,20,19,1,9]) false 1008091 :=
        B.mul v519 v522 rfl
  have v524 : B.Cell (digits [8,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) false 576624 :=
        B.inv v519 rfl
  have v525 : B.Cell (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8]) false 585970 :=
        charged B (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) v524 rfl (by decide +kernel)
  have v526 : B.Cell (digits [8,0,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8,1,9]) false 586096
        := charged B (digits [8,0]) v525 rfl (by decide +kernel)
  have v527 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,18,3,4,20,3,4,20,19,8,1,9]) false 1594187
        := B.mul v523 v526 rfl
  have v528 : B.Cell (digits [0,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) false 431399 := B.inv
        v521 rfl
  have v529 : B.Cell (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0]) false 440887 := charged B
        (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) v528 rfl (by decide +kernel)
  have v530 : B.Cell (digits [8,0,9,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        441081 := charged B (digits [8,0,9]) v529 rfl (by decide +kernel)
  have v531 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        2035268 := B.mul v527 v530 rfl
  have v532 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,0,8,1,9]) false 2051918
        := B.mul v517 v531 rfl
  have v533 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 2053491 :=
        B.mul v532 v272 rfl
  have v534 : B.Cell (digits [0,19,6,18,7,1]) false 1238 := charged B (digits [0]) v74 rfl (by decide +kernel)
  have v535 : B.Cell (digits [19,0,6,18,7,1]) false 5616 := B.mul v13 v534 rfl
  have v536 : B.Cell (digits [0,19,1,18]) false 4378 := B.inv v13 rfl
  have v537 : B.Cell (digits [19,1,18,0]) false 4552 := charged B (digits [19,1,18]) v536 rfl (by decide +kernel)
  have v538 : B.Cell (digits [0,6,19,1,18,0,7,1]) false 4810 := charged B (digits [0,6]) v537 rfl (by decide +kernel)
  have v539 : B.Cell (digits [19,0,6,1,18,0,7,1]) false 10426 := B.mul v535 v538 rfl
  have v540 : B.Cell (digits [6,19,7,18]) false 1180 := B.inv v74 rfl
  have v541 : B.Cell (digits [19,7,18,6]) false 1496 := charged B (digits [19,7,18]) v540 rfl (by decide +kernel)
  have v542 : B.Cell (digits [0,6,1,19,7,18,6,0,7,1]) false 1812 := charged B (digits [0,6,1]) v541 rfl (by decide +kernel)
  have v543 : B.Cell (digits [19,0,6,1,7,18,6,0,7,1]) false 12238 := B.mul v539 v542 rfl
  have v544 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,6,0,7,1,3,4,20,3,4,20]) false 16766 :=
        charged B (digits [21,5,2,21,5,2]) v543 rfl (by decide +kernel)
  have v545 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,7,3,4,20]) false 162071 := charged B (digits
        [21,5,2]) v68 rfl (by decide +kernel)
  have v546 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,3,4,20,9]) false 564300 := B.mul v545 v135 rfl
  have v547 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,9,3,4,20]) false 404493 := charged B (digits
        [21,5,2]) v135 rfl (by decide +kernel)
  have v548 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,3,4,20,1]) false 419429 := B.mul v547 v255 rfl
  have v549 : B.Cell (digits [8,21,5,2,21,5,2,6,3,4,20,3,4,20,1,9]) false 419497 := charged B (digits
        [8]) v548 rfl (by decide +kernel)
  have v550 : B.Cell (digits [21,5,2,21,5,2,0,6,3,4,20,3,4,20,1,9]) false 983797 := B.mul v546
        v549 rfl
  have v551 : B.Cell (digits [8,21,5,2,21,5,2,1,3,4,20,3,4,20]) false 564300 := B.inv v546 rfl
  have v552 : B.Cell (digits [21,5,2,21,5,2,1,3,4,20,3,4,20,8]) false 573414 := charged B (digits
        [21,5,2,21,5,2,1,3,4,20,3,4,20]) v551 rfl (by decide +kernel)
  have v553 : B.Cell (digits [8,0,21,5,2,21,5,2,1,3,4,20,3,4,20,8,1,9]) false 573540 := charged B
        (digits [8,0]) v552 rfl (by decide +kernel)
  have v554 : B.Cell (digits [21,5,2,21,5,2,0,6,1,3,4,20,3,4,20,8,1,9]) false 1557337 := B.mul
        v550 v553 rfl
  have v555 : B.Cell (digits [0,21,5,2,21,5,2,7,3,4,20,3,4,20]) false 419429 := B.inv v548 rfl
  have v556 : B.Cell (digits [21,5,2,21,5,2,7,3,4,20,3,4,20,0]) false 428685 := charged B (digits
        [21,5,2,21,5,2,7,3,4,20,3,4,20]) v555 rfl (by decide +kernel)
  have v557 : B.Cell (digits [8,0,9,21,5,2,21,5,2,7,3,4,20,3,4,20,0,8,1,9]) false 428879 := charged B
        (digits [8,0,9]) v556 rfl (by decide +kernel)
  have v558 : B.Cell (digits [21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,0,8,1,9]) false 1986216 :=
        B.mul v554 v557 rfl
  have v559 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,0,8,1,9]) false 2002982
        := B.mul v544 v558 rfl
  have v560 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 2004555 :=
        B.mul v559 v272 rfl
  constructor
  · have b : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 167687 :=
      B.rest v72 rfl (by decide)
    have v := (good _ _).mp b
    change R 167687 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X
        1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))))))))))) 1 at v
    change R 167687 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X
        10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) 1
    have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X 10)⁻¹ *
        (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
        ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ *
        (1))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [21,5,2,0,3,4,20,7]) false 159807 :=
      B.rest v68 rfl (by decide)
    have v := (good _ _).mp b
    change R 159807 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
        3)⁻¹ * (1))))))))) 1 at v
    change R 159807 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
        ((X 3))⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
        3))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
        3)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 406557 :=
      B.rest v139 rfl (by decide)
    have v := (good _ _).mp b
    change R 406557 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X
        1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))))))))))) 1 at v
    change R 406557 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X
        10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) 1
    have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X 10)⁻¹ *
        (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
        ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ *
        (1))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [21,5,2,6,3,4,20,9]) false 402229 :=
      B.rest v135 rfl (by decide)
    have v := (good _ _).mp b
    change R 402229 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
        4)⁻¹ * (1))))))))) 1 at v
    change R 402229 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
        ((X 4))⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
        4))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
        4)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X
        2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
    have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ *
        (X 1))⁻¹ * ((X 9))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X
        1) * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) *
        (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 78748 :=
      B.rest v189 rfl (by decide)
    have v := (good _ _).mp b
    change R 78748 ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
        0)⁻¹ * ((X 9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
        (1))))))))))))))))) 1 at v
    change R 78748 (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
        0)⁻¹) * ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
        0)⁻¹)⁻¹) 1
    have hw : (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) *
        ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹) =
        ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
        9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
        (1))))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 78806 :=
      B.rest v191 rfl (by decide)
    have v := (good _ _).mp b
    change R 78806 ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
        ((X 0)⁻¹ * ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
        (1))))))))))))))))) 1 at v
    change R 78806 (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
        0)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
        0)⁻¹)⁻¹) 1
    have hw : (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)
        * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹)
        = ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
        ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
        (1))))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [2,8,3,11]) false 4175 :=
      B.rest v192 rfl (by decide)
    have v := (good _ _).mp b
    change R 4175 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
    change R 4175 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,8,3,11]) false 4175 :=
      B.rest v192 rfl (by decide)
    have v := (good _ _).mp b
    change R 4175 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
    change R 4175 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,4,3,13]) false 34721 :=
      B.rest v47 rfl (by decide)
    have v := (good _ _).mp b
    change R 34721 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
    change R 34721 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,4,3,13]) false 34721 :=
      B.rest v47 rfl (by decide)
    have v := (good _ _).mp b
    change R 34721 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
    change R 34721 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
    have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
    have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 169578 :=
      B.rest v230 rfl (by decide)
    have v := (good _ _).mp b
    change R 169578 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
        ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
        at v
    change R 169578 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
        0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
    have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
        (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
        * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
        0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 169578 :=
      B.rest v230 rfl (by decide)
    have v := (good _ _).mp b
    change R 169578 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
        ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
        at v
    change R 169578 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
        0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
    have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
        (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
        * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
        0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [2,6,3,7]) false 78336 :=
      B.rest v92 rfl (by decide)
    have v := (good _ _).mp b
    change R 78336 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
    change R 78336 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,6,3,7]) false 78336 :=
      B.rest v92 rfl (by decide)
    have v := (good _ _).mp b
    change R 78336 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
    change R 78336 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [8,10,9,11]) false 46886 :=
      B.rest v248 rfl (by decide)
    have v := (good _ _).mp b
    change R 46886 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
    change R 46886 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [8,10,9,11]) false 46886 :=
      B.rest v248 rfl (by decide)
    have v := (good _ _).mp b
    change R 46886 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
    change R 46886 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
    have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
    have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 774772 :=
      B.rest v290 rfl (by decide)
    have v := (good _ _).mp b
    change R 774772 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
        0)⁻¹ * (1))))))))) 1 at v
    change R 774772 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
        * (X 3)⁻¹) * ((X 0))⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
        3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
        * ((X 0)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 774772 :=
      B.rest v290 rfl (by decide)
    have v := (good _ _).mp b
    change R 774772 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
        0)⁻¹ * (1))))))))) 1 at v
    change R 774772 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
        * (X 3)⁻¹) * ((X 0))⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
        3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
        * ((X 0)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 2887588 :=
      B.rest v355 rfl (by decide)
    have v := (good _ _).mp b
    change R 2887588 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
        3)⁻¹ * (1))))))))) 1 at v
    change R 2887588 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
        (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
        3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
        0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 2887588 :=
      B.rest v355 rfl (by decide)
    have v := (good _ _).mp b
    change R 2887588 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
        3)⁻¹ * (1))))))))) 1 at v
    change R 2887588 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
        (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
        3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
        0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
    have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
    have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [15,4,14,5]) false 31690 :=
      B.rest v365 rfl (by decide)
    have v := (good _ _).mp b
    change R 31690 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
    change R 31690 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [15,4,14,5]) false 31690 :=
      B.rest v365 rfl (by decide)
    have v := (good _ _).mp b
    change R 31690 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
    change R 31690 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
    have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
    have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 393074 :=
      B.rest v406 rfl (by decide)
    have v := (good _ _).mp b
    change R 393074 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
        19)⁻¹ * (1))))))))) 1 at v
    change R 393074 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
        19))⁻¹) 1
    have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
        = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
        (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 393074 :=
      B.rest v406 rfl (by decide)
    have v := (good _ _).mp b
    change R 393074 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
        19)⁻¹ * (1))))))))) 1 at v
    change R 393074 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
        19))⁻¹) 1
    have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
        = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
        (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [12,14,13,15]) false 612 :=
      B.rest v103 rfl (by decide)
    have v := (good _ _).mp b
    change R 612 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
    change R 612 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [12,14,13,15]) false 612 :=
      B.rest v103 rfl (by decide)
    have v := (good _ _).mp b
    change R 612 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
    change R 612 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,0,5,1]) false 128798 :=
      B.rest v60 rfl (by decide)
    have v := (good _ _).mp b
    change R 128798 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
    change R 128798 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,0,5,1]) false 128798 :=
      B.rest v60 rfl (by decide)
    have v := (good _ _).mp b
    change R 128798 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
    change R 128798 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,6,5,7]) false 319832 :=
      B.rest v127 rfl (by decide)
    have v := (good _ _).mp b
    change R 319832 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
    change R 319832 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,6,5,7]) false 319832 :=
      B.rest v127 rfl (by decide)
    have v := (good _ _).mp b
    change R 319832 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
    change R 319832 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,8,5,9]) false 8020 :=
      B.rest v231 rfl (by decide)
    have v := (good _ _).mp b
    change R 8020 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
    change R 8020 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,8,5,9]) false 8020 :=
      B.rest v231 rfl (by decide)
    have v := (good _ _).mp b
    change R 8020 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
    change R 8020 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [12,8,13,9]) false 564 :=
      B.rest v407 rfl (by decide)
    have v := (good _ _).mp b
    change R 564 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
    change R 564 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [12,8,13,9]) false 564 :=
      B.rest v407 rfl (by decide)
    have v := (good _ _).mp b
    change R 564 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
    change R 564 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 394529 :=
      B.rest v426 rfl (by decide)
    have v := (good _ _).mp b
    change R 394529 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹
        * ((X 3)⁻¹ * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ *
        (1)))))))))))))))) 1 at v
    change R 394529 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹
        * (X 3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) 1
    have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X
        3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) = ((X 9) * ((X
        1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) *
        ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 363137 :=
      B.rest v428 rfl (by decide)
    have v := (good _ _).mp b
    change R 363137 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
        10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) 1 at v
    change R 363137 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X
        10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 10)⁻¹
        * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) = ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X
        0)⁻¹ * ((X 3)⁻¹ * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
    have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
    have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 676479 :=
      B.rest v451 rfl (by decide)
    have v := (good _ _).mp b
    change R 676479 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
        (1)))))))) 1 at v
    change R 676479 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
        ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 676479 :=
      B.rest v451 rfl (by decide)
    have v := (good _ _).mp b
    change R 676479 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
        (1)))))))) 1 at v
    change R 676479 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
        ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
        11))⁻¹) 1
    have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
        (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
        11))⁻¹) 1
    have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
        (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 578417 :=
      B.rest v472 rfl (by decide)
    have v := (good _ _).mp b
    change R 578417 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X
        5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
    change R 578417 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
        11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
        ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
        2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 578417 :=
      B.rest v472 rfl (by decide)
    have v := (good _ _).mp b
    change R 578417 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X
        5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
    change R 578417 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
        11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
        ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
        2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) *
        (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
    have hw : (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) * (X
        2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X
        9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
    have hw : (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9)⁻¹ *
        (X 2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 50338 :=
      B.rest v486 rfl (by decide)
    have v := (odd _ _).mp b
    change R 50338 ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X
        2)⁻¹ * ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ *
        (1))))))))))))))))) j at v
    change R 50338 (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) *
        ((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) j
    have hw : (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X
        5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = ((X 5) *
        ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5) * ((X 2)
        * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * (1))))))))))))))))) :=
        by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 54808 :=
      B.rest v488 rfl (by decide)
    have v := (odd _ _).mp b
    change R 54808 ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X
        2)⁻¹ * ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ *
        (1))))))))))))))))) j at v
    change R 54808 (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) *
        ((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) j
    have hw : (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X
        5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = ((X 5) *
        ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5) * ((X 2)
        * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * (1))))))))))))))))) :=
        by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
        3)⁻¹)⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
        (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    change R 0 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
        3)⁻¹)⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
        (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [15,4,12,5,13]) false 8930 :=
      B.rest v489 rfl (by decide)
    have v := (good _ _).mp b
    change R 8930 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
    change R 8930 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
    have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
        * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [15,4,12,5,13]) false 8930 :=
      B.rest v489 rfl (by decide)
    have v := (good _ _).mp b
    change R 8930 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
    change R 8930 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
    have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
        * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [12,14,39]) false 404 :=
      B.rest v105 rfl (by decide)
    have v := (good _ _).mp b
    change R 404 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
    change R 404 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [12,14,39]) false 404 :=
      B.rest v105 rfl (by decide)
    have v := (good _ _).mp b
    change R 404 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
    change R 404 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v140 rfl (by decide)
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
      B.rest v140 rfl (by decide)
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
  · have b : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 442743 :=
      B.rest v495 rfl (by decide)
    have v := (good _ _).mp b
    change R 442743 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0)
        * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
        (1))))))))))))))))) 1 at v
    change R 442743 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
        ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
        3))⁻¹) 1
    have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
        0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
        3))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) *
        ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
        (1))))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 431695 :=
      B.rest v500 rfl (by decide)
    have v := (good _ _).mp b
    change R 431695 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
        0) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹
        * (1))))))))))))))))) 1 at v
    change R 431695 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
  · have b : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 200675 :=
      B.rest v505 rfl (by decide)
    have v := (good _ _).mp b
    change R 200675 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3)
        * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
        (1))))))))))))))))) 1 at v
    change R 200675 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
        ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
        4))⁻¹) 1
    have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
        3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
        4))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3) *
        ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
        (1))))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 182991 :=
      B.rest v509 rfl (by decide)
    have v := (good _ _).mp b
    change R 182991 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
        3) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 4)⁻¹
        * (1))))))))))))))))) 1 at v
    change R 182991 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
  · have b : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 2053491 :=
      B.rest v533 rfl (by decide)
    have v := (good _ _).mp b
    change R 2053491 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X
        0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) *
        ((X 10) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
    change R 2053491 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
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
  · have b : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 2004555 :=
      B.rest v560 rfl (by decide)
    have v := (good _ _).mp b
    change R 2004555 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ *
        ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹
        * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
    change R 2004555 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
        ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
        10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 11))⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X 0)
        * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ *
        (X 2)⁻¹ * (X 1))⁻¹ * ((X 11))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹
        * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X
        2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v

#print axioms derive
end
end MIPStar.Connes.Phase3Gap.Precut
