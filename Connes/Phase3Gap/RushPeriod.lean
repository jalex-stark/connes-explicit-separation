import Connes.Phase3Gap.Fare
import Connes.Phase3Gap.RushSaber
import Connes.BlockBias.SaberPeriod

/-! Reuse the signed reductions with the sum of the actual generator
costs on each conjugating word. All subsequent bounds are kernel checked. -/
namespace MIPStar.Connes.Phase3Gap.RushPeriod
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

structure Costs (R : ℕ → G → G → Prop) (X : Fin 20 → G) (j : G) : Prop where
  c0 : R 1470454 ((X 1) * (X 1) * (X 1) * (X 1) * (X 1) * (X 1)) 1
  c1 : R 130812 ((X 0) * (X 1) * (X 1) * (X 1) * (X 0)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c2 : R 0 (1) 1
  c3 : R 219834 ((X 2) * (X 1) * (X 1) * (X 1) * (X 2)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c4 : R 442574 ((X 3) * (X 1) * (X 1) * (X 1) * (X 3)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c5 : R 1109872 ((X 4) * (X 1) * (X 1) * (X 1) * (X 4)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c6 : R 1371938 ((X 5) * (X 1) * (X 1) * (X 1) * (X 5)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c7 : R 144798 ((X 6) * (X 1) * (X 1) * (X 1) * (X 6)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c8 : R 378084 ((X 7) * (X 1) * (X 1) * (X 1) * (X 7)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c9 : R 65442 ((X 8) * (X 1) * (X 1) * (X 1) * (X 8)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c10 : R 221778 ((X 9) * (X 1) * (X 1) * (X 1) * (X 9)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c11 : R 1163072 ((X 10) * (X 1) * (X 1) * (X 1) * (X 10)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c12 : R 2496988 ((X 11) * (X 1) * (X 1) * (X 1) * (X 11)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c13 : R 4831090 ((X 12) * (X 1) * (X 1) * (X 1) * (X 12)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c14 : R 2153490 ((X 13) * (X 1) * (X 1) * (X 1) * (X 13)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c15 : R 7341368 ((X 14) * (X 1) * (X 1) * (X 1) * (X 14)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c16 : R 4539606 ((X 15) * (X 1) * (X 1) * (X 1) * (X 15)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c17 : R 78532 ((X 16) * (X 1) * (X 1) * (X 1) * (X 16)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c18 : R 87490 ((X 17) * (X 1) * (X 1) * (X 1) * (X 17)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c19 : R 1379144 ((X 18) * (X 1) * (X 1) * (X 1) * (X 18)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1
  c20 : R 614108 ((X 19) * (X 1) * (X 1) * (X 1) * (X 19)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) 1

set_option maxHeartbeats 22000000 in
theorem derive {G : Type} [Group G] (X : Fin 20 → G) (B : Book X RushSaber.fee) (j : G)
    (R : ℕ → G → G → Prop) (good : ∀ r p, B.defect false r p ↔ R r p 1)
    (_odd : ∀ r p, B.defect true r p ↔ R r p j) (h : RushSaber.Inputs R X j) :
    Costs R X j := by
  have v0 : B.Cell (digits [16,6,17,0]) false 4415 := by
    apply (good _ _).mpr
    change R 4415 ((X 8) * ((X 3) * ((X 8)⁻¹ * ((X 0) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c5
  have v1 : B.Cell (digits [1,16,6,17,0,0]) false 4473 := charged B (digits [1]) v0 rfl (by decide +kernel)
  have v2 : B.Cell (digits [16,6,6,17,0,0]) false 8888 := B.mul v0 v1 rfl
  have v3 : B.Cell (digits [1,1,16,6,6,17,0,0,0,0]) false 9004 := charged B (digits [1,1]) v2 rfl (by decide +kernel)
  have v4 : B.Cell (digits [16,6,6,6,6,17,0,0,0,0]) false 17892 := B.mul v2 v3 rfl
  have v5 : B.Cell (digits [1,1,1,1,16,6,6,6,6,17,0,0,0,0,0,0,0,0]) false 18124 := charged B (digits
        [1,1,1,1]) v4 rfl (by decide +kernel)
  have v6 : B.Cell (digits [16,6,6,6,6,6,6,6,6,17,0,0,0,0,0,0,0,0]) false 36016 := B.mul v4 v5 rfl
  have v7 : B.Cell (digits [1,1,1,1,1,1,1,1,16,6,17,0,0,0,0,0,0,0,0,0]) false 4879 := charged B
        (digits [1,1,1,1,1,1,1,1]) v0 rfl (by decide +kernel)
  have v8 : B.Cell (digits [16,6,6,6,6,6,6,6,6,6,17,0,0,0,0,0,0,0,0,0]) false 40895 := B.mul v6
        v7 rfl
  have v9 : B.Cell (digits [1,1,1,1,1,1,1,1,1,16,6,6,6,6,6,6,6,6,6,17,0,0,0,0,0,0,0,0,0,0,0,0,
         0,0,0,0,0,0]) false 41417 := charged B (digits [1,1,1,1,1,1,1,1,1]) v8 rfl (by decide +kernel)
  have v10 : B.Cell (digits [16,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,17,0,0,0,0,0,0,0,0,0,0,0,0,
         0,0,0,0,0,0]) false 82312 := B.mul v8 v9 rfl
  have v11 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,16,6,17,0,0,0,0,0,0,0,0,0,0,0,
         0,0,0,0,0,0,0,0]) false 5459 := charged B (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) v0
        rfl (by decide +kernel)
  have v12 : B.Cell (digits [16,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,17,0,0,0,0,0,0,0,0,0,0,0,
         0,0,0,0,0,0,0,0]) false 87771 := B.mul v10 v11 rfl
  have v13 : B.Cell (digits [32,32,32,1]) false 835 := by
    apply (good _ _).mpr
    change R 835 ((X 16) * ((X 16) * ((X 16) * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c7
  have v14 : B.Cell (digits [0,33,33,33]) false 835 := B.inv v13 rfl
  have v15 : B.Cell (digits [32,32,32,0,33,33,33,33,33,33]) false 1009 := charged B (digits
        [32,32,32]) v14 rfl (by decide +kernel)
  have v16 : B.Cell (digits [0,0,33,33,33,33,33,33]) false 1844 := B.mul v14 v15 rfl
  have v17 : B.Cell (digits [32,32,32,32,32,32,0,0,33,33,33,33,33,33,33,33,33,33,33,33]) false
        2192 := charged B (digits [32,32,32,32,32,32]) v16 rfl (by decide +kernel)
  have v18 : B.Cell (digits [0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33]) false 4036 := B.mul
        v16 v17 rfl
  have v19 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,0,0,0,0,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 4732 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32]) v18 rfl (by decide +kernel)
  have v20 : B.Cell (digits [0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33]) false 8768 := B.mul v18 v19 rfl
  have v21 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 2227 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32]) v14 rfl (by decide +kernel)
  have v22 : B.Cell (digits [0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33]) false 10995 := B.mul v20 v21 rfl
  have v23 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 12561 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32]) v22 rfl (by decide +kernel)
  have v24 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 23556 := B.mul v22 v23 rfl
  have v25 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33]) false 3967 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32]) v14 rfl (by decide +kernel)
  have v26 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 27523 := B.mul v24 v25 rfl
  have v27 : B.Cell (digits [34,32,34,3]) false 2395 := by
    apply (good _ _).mpr
    change R 2395 ((X 17) * ((X 16) * ((X 17) * ((X 1)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c9
  have v28 : B.Cell (digits [2,35,33,35]) false 2395 := B.inv v27 rfl
  have v29 : B.Cell (digits [0,0,0,35]) false 976 := by
    apply (good _ _).mpr
    change R 976 ((X 0) * ((X 0) * ((X 0) * ((X 17)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c8
  have v30 : B.Cell (digits [34,1,1,1]) false 976 := B.inv v29 rfl
  have v31 : B.Cell (digits [32,32,32,32,32,32,0,33,33,33,33,33,33,33,33,33]) false 1183 := charged B
        (digits [32,32,32,32,32,32]) v14 rfl (by decide +kernel)
  have v32 : B.Cell (digits [0,0,0,33,33,33,33,33,33,33,33,33]) false 3027 := B.mul v16 v31 rfl
  have v33 : B.Cell (digits [34,33,33,33,33,33,33,33,33,33]) false 4003 := B.mul v30 v32 rfl
  have v34 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,34,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 4583 := charged B (digits [32,32,32,32,32,32,32,32,32,32])
        v33 rfl (by decide +kernel)
  have v35 : B.Cell (digits
        [34,32,34,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 8586 := B.mul
        v33 v34 rfl
  have v36 : B.Cell (digits [2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false
        10981 := B.mul v28 v35 rfl
  have v37 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,2,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 12083 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v36 rfl (by decide +kernel)
  have v38 : B.Cell (digits [2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 23064 := B.mul v36 v37 rfl
  have v39 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,2,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 13185 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v36 rfl (by decide +kernel)
  have v40 : B.Cell (digits [2,2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 36249 := B.mul v38 v39 rfl
  have v41 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3,3,3]) false 36249 := B.inv v40 rfl
  have v42 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3]) false 63772 := B.mul
        v26 v41 rfl
  have v43 : B.Cell (digits [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 63772 := B.inv
        v42 rfl
  have v44 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]) false 64874 := charged B
        (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) v43 rfl (by decide +kernel)
  have v45 : B.Cell (digits [16,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,17,2,2,2]) false 152645 :=
        B.mul v12 v44 rfl
  have v46 : B.Cell (digits [16,16,3]) false 7747 := by
    apply (good _ _).mpr
    change R 7747 ((X 8) * ((X 8) * ((X 1)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c17
  have v47 : B.Cell (digits [2,16,16,3,3]) false 8411 := charged B (digits [2]) v46 rfl (by decide +kernel)
  have v48 : B.Cell (digits [16,16,16,16,3,3]) false 16158 := B.mul v46 v47 rfl
  have v49 : B.Cell (digits [2,2,16,16,3,3,3]) false 9075 := charged B (digits [2,2]) v46 rfl (by decide +kernel)
  have v50 : B.Cell (digits [16,16,16,16,16,16,3,3,3]) false 25233 := B.mul v48 v49 rfl
  have v51 : B.Cell (digits [16,16,16,16,16,16,16,3,3,3,17]) false 26233 := charged B (digits [16])
        v50 rfl (by decide +kernel)
  have v52 : B.Cell (digits [2,2,2,17,17,17,17,17,17]) false 25233 := B.inv v50 rfl
  have v53 : B.Cell (digits [17,17,17,17,17,17,2,2,2]) false 31233 := charged B (digits
        [17,17,17,17,17,17]) v52 rfl (by decide +kernel)
  have v54 : B.Cell (digits [16,2,2,2,17,17,17,17,17,17,17,2,2,2,16,3,3,3,17]) false 35225 :=
        charged B (digits [16,2,2,2,17]) v53 rfl (by decide +kernel)
  have v55 : B.Cell (digits [2,2,2,16,3,3,3,17]) false 61458 := B.mul v51 v54 rfl
  have v56 : B.Cell (digits [16,3,3,3,17,2,2,2]) false 63450 := charged B (digits [3,3,3]) v55 rfl (by decide +kernel)
  have v57 : B.Cell (digits [3,3,3,16,2,2,2,17]) false 63450 := B.inv v56 rfl
  have v58 : B.Cell (digits [16,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,2,2,17]) false 216095 :=
        B.mul v45 v57 rfl
  have v59 : B.Cell (digits [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,2,2]) false 217095 := charged B
        (digits [17]) v58 rfl (by decide +kernel)
  have v60 : B.Cell (digits [3,3,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]) false 217095 := B.inv
        v59 rfl
  have v61 : B.Cell (digits [20,3,3,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,21]) false 217153 :=
        charged B (digits [20]) v60 rfl (by decide +kernel)
  have v62 : B.Cell (digits [20,6,21,1]) false 1077 := by
    apply (good _ _).mpr
    change R 1077 ((X 10) * ((X 3) * ((X 10)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c0
  have v63 : B.Cell (digits [0,20,6,21,1,1]) false 1135 := charged B (digits [0]) v62 rfl (by decide +kernel)
  have v64 : B.Cell (digits [20,6,6,21,1,1]) false 2212 := B.mul v62 v63 rfl
  have v65 : B.Cell (digits [0,0,20,6,6,21,1,1,1,1]) false 2328 := charged B (digits [0,0]) v64 rfl (by decide +kernel)
  have v66 : B.Cell (digits [20,6,6,6,6,21,1,1,1,1]) false 4540 := B.mul v64 v65 rfl
  have v67 : B.Cell (digits [0,0,0,0,20,6,6,6,6,21,1,1,1,1,1,1,1,1]) false 4772 := charged B (digits
        [0,0,0,0]) v66 rfl (by decide +kernel)
  have v68 : B.Cell (digits [20,6,6,6,6,6,6,6,6,21,1,1,1,1,1,1,1,1]) false 9312 := B.mul v66 v67 rfl
  have v69 : B.Cell (digits [0,0,0,0,0,0,0,0,20,6,21,1,1,1,1,1,1,1,1,1]) false 1541 := charged B
        (digits [0,0,0,0,0,0,0,0]) v62 rfl (by decide +kernel)
  have v70 : B.Cell (digits [20,6,6,6,6,6,6,6,6,6,21,1,1,1,1,1,1,1,1,1]) false 10853 := B.mul v68
        v69 rfl
  have v71 : B.Cell (digits [0,0,0,0,0,0,0,0,0,20,6,6,6,6,6,6,6,6,6,21,1,1,1,1,1,1,1,1,1,1,1,1,
         1,1,1,1,1,1]) false 11375 := charged B (digits [0,0,0,0,0,0,0,0,0]) v70 rfl (by decide +kernel)
  have v72 : B.Cell (digits [20,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,21,1,1,1,1,1,1,1,1,1,1,1,1,
         1,1,1,1,1,1]) false 22228 := B.mul v70 v71 rfl
  have v73 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,6,21,1,1,1,1,1,1,1,1,1,1,1,
         1,1,1,1,1,1,1,1]) false 2121 := charged B (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) v62
        rfl (by decide +kernel)
  have v74 : B.Cell (digits [20,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,21,1,1,1,1,1,1,1,1,1,1,1,
         1,1,1,1,1,1,1,1]) false 24349 := B.mul v72 v73 rfl
  have v75 : B.Cell (digits [20,3,3,3,21,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 241502 :=
        B.mul v61 v74 rfl
  have v76 : B.Cell (digits [20,3,3,3,21,3,3,3]) false 305274 := B.mul v75 v42 rfl
  have v77 : B.Cell (digits [2,2,2,20,2,2,2,21]) false 305274 := B.inv v76 rfl
  have v78 : B.Cell (digits [20,2,2,2,21,2,2,2]) false 307382 := charged B (digits [20,2,2,2,21]) v77 rfl (by decide +kernel)
  have v79 : B.Cell (digits [3,3,3,20,3,3,3,21]) false 307382 := B.inv v78 rfl
  have v80 : B.Cell (digits [20,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,21]) false 63830 :=
        charged B (digits [20]) v43 rfl (by decide +kernel)
  have v81 : B.Cell (digits [20,0,21,27]) false 647 := by
    apply (good _ _).mpr
    change R 647 ((X 10) * ((X 0) * ((X 10)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c2
  have v82 : B.Cell (digits [26,20,0,21,27,27]) false 847 := charged B (digits [26]) v81 rfl (by decide +kernel)
  have v83 : B.Cell (digits [20,0,0,21,27,27]) false 1494 := B.mul v81 v82 rfl
  have v84 : B.Cell (digits [26,26,20,0,0,21,27,27,27,27]) false 1894 := charged B (digits [26,26])
        v83 rfl (by decide +kernel)
  have v85 : B.Cell (digits [20,0,0,0,0,21,27,27,27,27]) false 3388 := B.mul v83 v84 rfl
  have v86 : B.Cell (digits [26,26,26,26,20,0,0,0,0,21,27,27,27,27,27,27,27,27]) false 4188 :=
        charged B (digits [26,26,26,26]) v85 rfl (by decide +kernel)
  have v87 : B.Cell (digits [20,0,0,0,0,0,0,0,0,21,27,27,27,27,27,27,27,27]) false 7576 := B.mul
        v85 v86 rfl
  have v88 : B.Cell (digits [26,26,26,26,26,26,26,26,20,0,21,27,27,27,27,27,27,27,27,27]) false
        2247 := charged B (digits [26,26,26,26,26,26,26,26]) v81 rfl (by decide +kernel)
  have v89 : B.Cell (digits [20,0,0,0,0,0,0,0,0,0,21,27,27,27,27,27,27,27,27,27]) false 9823 :=
        B.mul v87 v88 rfl
  have v90 : B.Cell (digits [26,26,26,26,26,26,26,26,26,20,0,0,0,0,0,0,0,0,0,21,27,27,27,27,27,
         27,27,27,27,27,27,27,27,27,27,27,27,27]) false 11623 := charged B (digits
        [26,26,26,26,26,26,26,26,26]) v89 rfl (by decide +kernel)
  have v91 : B.Cell (digits [20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,27,27,27,27,27,27,27,27,
         27,27,27,27,27,27,27,27,27,27]) false 21446 := B.mul v89 v90 rfl
  have v92 : B.Cell (digits [26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,20,0,21,27,
         27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27]) false 4247 := charged B (digits
        [26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26]) v81 rfl (by decide +kernel)
  have v93 : B.Cell (digits [20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,27,27,27,27,27,27,27,
         27,27,27,27,27,27,27,27,27,27,27,27]) false 25693 := B.mul v91 v92 rfl
  have v94 : B.Cell (digits [20,2,2,2,21,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,
         27]) false 89523 := B.mul v80 v93 rfl
  have v95 : B.Cell (digits [5,10,4,27]) false 8398 := by
    apply (good _ _).mpr
    change R 8398 ((X 2)⁻¹ * ((X 5) * ((X 2) * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c25
  have v96 : B.Cell (digits [26,5,10,4,27,27]) false 8598 := charged B (digits [26]) v95 rfl (by decide +kernel)
  have v97 : B.Cell (digits [5,10,10,4,27,27]) false 16996 := B.mul v95 v96 rfl
  have v98 : B.Cell (digits [26,26,5,10,10,4,27,27,27,27]) false 17396 := charged B (digits [26,26])
        v97 rfl (by decide +kernel)
  have v99 : B.Cell (digits [5,10,10,10,10,4,27,27,27,27]) false 34392 := B.mul v97 v98 rfl
  have v100 : B.Cell (digits [26,26,26,26,5,10,10,10,10,4,27,27,27,27,27,27,27,27]) false 35192
        := charged B (digits [26,26,26,26]) v99 rfl (by decide +kernel)
  have v101 : B.Cell (digits [5,10,10,10,10,10,10,10,10,4,27,27,27,27,27,27,27,27]) false 69584
        := B.mul v99 v100 rfl
  have v102 : B.Cell (digits [26,26,26,26,26,26,26,26,5,10,4,27,27,27,27,27,27,27,27,27]) false
        9998 := charged B (digits [26,26,26,26,26,26,26,26]) v95 rfl (by decide +kernel)
  have v103 : B.Cell (digits [5,10,10,10,10,10,10,10,10,10,4,27,27,27,27,27,27,27,27,27]) false
        79582 := B.mul v101 v102 rfl
  have v104 : B.Cell (digits
        [26,26,26,26,26,26,26,26,26,5,10,10,10,10,10,10,10,10,10,4,27,27,27,
         27,27,27,27,27,27,27,27,27,27,27,27,27,27,27]) false 81382 := charged B (digits
        [26,26,26,26,26,26,26,26,26]) v103 rfl (by decide +kernel)
  have v105 : B.Cell (digits
        [5,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,4,27,27,27,
         27,27,27,27,27,27,27,27,27,27,27,27,27,27,27]) false 160964 := B.mul v103 v104 rfl
  have v106 : B.Cell (digits
        [26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,5,10,4,27,27,
         27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27]) false 11998 := charged B (digits
        [26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26]) v95 rfl (by decide +kernel)
  have v107 : B.Cell (digits
        [5,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,4,27,27,
         27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27]) false 172962 := B.mul v105 v106 rfl
  have v108 : B.Cell (digits [26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,5,11,11,
         11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,4]) false 172962 := B.inv v107 rfl
  have v109 : B.Cell (digits [2,8,3,11]) false 4175 := by
    apply (good _ _).mpr
    change R 4175 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c4
  have v110 : B.Cell (digits [10,2,8,3,11,11]) false 4839 := charged B (digits [10]) v109 rfl (by decide +kernel)
  have v111 : B.Cell (digits [2,8,8,3,11,11]) false 9014 := B.mul v109 v110 rfl
  have v112 : B.Cell (digits [10,10,2,8,8,3,11,11,11,11]) false 10342 := charged B (digits [10,10])
        v111 rfl (by decide +kernel)
  have v113 : B.Cell (digits [2,8,8,8,8,3,11,11,11,11]) false 19356 := B.mul v111 v112 rfl
  have v114 : B.Cell (digits [10,10,10,10,2,8,8,8,8,3,11,11,11,11,11,11,11,11]) false 22012 :=
        charged B (digits [10,10,10,10]) v113 rfl (by decide +kernel)
  have v115 : B.Cell (digits [2,8,8,8,8,8,8,8,8,3,11,11,11,11,11,11,11,11]) false 41368 := B.mul
        v113 v114 rfl
  have v116 : B.Cell (digits [10,10,10,10,10,10,10,10,2,8,3,11,11,11,11,11,11,11,11,11]) false
        9487 := charged B (digits [10,10,10,10,10,10,10,10]) v109 rfl (by decide +kernel)
  have v117 : B.Cell (digits [2,8,8,8,8,8,8,8,8,8,3,11,11,11,11,11,11,11,11,11]) false 50855 :=
        B.mul v115 v116 rfl
  have v118 : B.Cell (digits
        [10,10,10,10,10,10,10,10,10,2,8,8,8,8,8,8,8,8,8,3,11,11,11,11,11,11,
         11,11,11,11,11,11,11,11,11,11,11,11]) false 56831 := charged B (digits
        [10,10,10,10,10,10,10,10,10]) v117 rfl (by decide +kernel)
  have v119 : B.Cell (digits
        [2,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,11,11,11,11,11,11,11,11,11,
         11,11,11,11,11,11,11,11,11]) false 107686 := B.mul v117 v118 rfl
  have v120 : B.Cell (digits [10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,2,8,3,11,11,
         11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]) false 16127 := charged B (digits
        [10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10]) v109 rfl (by decide +kernel)
  have v121 : B.Cell (digits [2,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,11,11,11,11,11,11,11,11,
         11,11,11,11,11,11,11,11,11,11,11]) false 123813 := B.mul v119 v120 rfl
  have v122 : B.Cell (digits
        [10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,2,9,9,9,9,
         9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,3]) false 123813 := B.inv v121 rfl
  have v123 : B.Cell (digits [20,8,21,7]) false 803 := by
    apply (good _ _).mpr
    change R 803 ((X 10) * ((X 4) * ((X 10)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c1
  have v124 : B.Cell (digits [6,20,8,21,7,7]) false 1003 := charged B (digits [6]) v123 rfl (by decide +kernel)
  have v125 : B.Cell (digits [20,8,8,21,7,7]) false 1806 := B.mul v123 v124 rfl
  have v126 : B.Cell (digits [6,6,20,8,8,21,7,7,7,7]) false 2206 := charged B (digits [6,6]) v125 rfl (by decide +kernel)
  have v127 : B.Cell (digits [20,8,8,8,8,21,7,7,7,7]) false 4012 := B.mul v125 v126 rfl
  have v128 : B.Cell (digits [6,6,6,6,20,8,8,8,8,21,7,7,7,7,7,7,7,7]) false 4812 := charged B
        (digits [6,6,6,6]) v127 rfl (by decide +kernel)
  have v129 : B.Cell (digits [20,8,8,8,8,8,8,8,8,21,7,7,7,7,7,7,7,7]) false 8824 := B.mul v127
        v128 rfl
  have v130 : B.Cell (digits [6,6,6,6,6,6,6,6,20,8,21,7,7,7,7,7,7,7,7,7]) false 2403 := charged B
        (digits [6,6,6,6,6,6,6,6]) v123 rfl (by decide +kernel)
  have v131 : B.Cell (digits [20,8,8,8,8,8,8,8,8,8,21,7,7,7,7,7,7,7,7,7]) false 11227 := B.mul
        v129 v130 rfl
  have v132 : B.Cell (digits [6,6,6,6,6,6,6,6,6,20,8,8,8,8,8,8,8,8,8,21,7,7,7,7,7,7,7,7,7,7,7,7,
         7,7,7,7,7,7]) false 13027 := charged B (digits [6,6,6,6,6,6,6,6,6]) v131 rfl (by decide +kernel)
  have v133 : B.Cell (digits [20,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,21,7,7,7,7,7,7,7,7,7,7,7,7,
         7,7,7,7,7,7]) false 24254 := B.mul v131 v132 rfl
  have v134 : B.Cell (digits [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,20,8,21,7,7,7,7,7,7,7,7,7,7,7,
         7,7,7,7,7,7,7,7]) false 4403 := charged B (digits [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6])
        v123 rfl (by decide +kernel)
  have v135 : B.Cell (digits [20,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,21,7,7,7,7,7,7,7,7,7,7,7,
         7,7,7,7,7,7,7,7]) false 28657 := B.mul v133 v134 rfl
  have v136 : B.Cell (digits [20,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,21,2,2,2]) false 245752 :=
        B.mul v135 v59 rfl
  have v137 : B.Cell (digits [20,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,3,3,21]) false 553134
        := B.mul v136 v79 rfl
  have v138 : B.Cell (digits [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,3,3]) false 553192 :=
        charged B (digits [21]) v137 rfl (by decide +kernel)
  have v139 : B.Cell (digits [2,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,3,3,3]) false 553856 :=
        charged B (digits [2]) v138 rfl (by decide +kernel)
  have v140 : B.Cell (digits [10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,3,3,3])
        false 677669 := B.mul v122 v139 rfl
  have v141 : B.Cell (digits
        [5,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,3,3,3,4]) false 679211 :=
        charged B (digits [5]) v140 rfl (by decide +kernel)
  have v142 : B.Cell (digits
        [26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,5,3,3,3,4]) false 852173 :=
        B.mul v108 v141 rfl
  have v143 : B.Cell (digits [2,17,17]) false 7747 := B.inv v46 rfl
  have v144 : B.Cell (digits [17,17,2]) false 9747 := charged B (digits [17,17]) v143 rfl (by decide +kernel)
  have v145 : B.Cell (digits [2,4,17,17,2,5,3]) false 11953 := charged B (digits [2,4]) v144 rfl (by decide +kernel)
  have v146 : B.Cell (digits [16,16,4,17,17,2,5,3]) false 19700 := B.mul v46 v145 rfl
  have v147 : B.Cell (digits [2,4,3,16,16,5,17,17]) false 19700 := B.inv v146 rfl
  have v148 : B.Cell (digits [16,4,17,14]) false 7787 := by
    apply (good _ _).mpr
    change R 7787 ((X 8) * ((X 2) * ((X 8)⁻¹ * ((X 7) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c19
  have v149 : B.Cell (digits [16,16,4,17,14,17]) false 8787 := charged B (digits [16]) v148 rfl (by decide +kernel)
  have v150 : B.Cell (digits [2,4,3,16,14,17]) false 28487 := B.mul v147 v149 rfl
  have v151 : B.Cell (digits [16,14,17,12]) false 4176 := by
    apply (good _ _).mpr
    change R 4176 ((X 8) * ((X 7) * ((X 8)⁻¹ * ((X 6) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c15
  have v152 : B.Cell (digits [13,16,15,17]) false 4176 := B.inv v151 rfl
  have v153 : B.Cell (digits [16,15,17,13]) false 6234 := charged B (digits [16,15,17]) v152 rfl (by decide +kernel)
  have v154 : B.Cell (digits [2,4,3,13]) false 34721 := B.mul v150 v153 rfl
  have v155 : B.Cell (digits [12,2,5,3]) false 34721 := B.inv v154 rfl
  have v156 : B.Cell (digits [2,5,3,12]) false 37591 := charged B (digits [2,5,3]) v155 rfl (by decide +kernel)
  have v157 : B.Cell (digits [12,2,2,2,2,5,3,12,3,3,3,13]) false 39651 := charged B (digits
        [12,2,2,2]) v156 rfl (by decide +kernel)
  have v158 : B.Cell (digits [2,4,2,2,2,5,3,12,3,3,3,13]) false 74372 := B.mul v154 v157 rfl
  have v159 : B.Cell (digits [12,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,13]) false 63840 :=
        charged B (digits [12]) v43 rfl (by decide +kernel)
  have v160 : B.Cell (digits [12,0,13,1]) false 700 := by
    apply (good _ _).mpr
    change R 700 ((X 6) * ((X 0) * ((X 6)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c16
  have v161 : B.Cell (digits [0,12,0,13,1,1]) false 758 := charged B (digits [0]) v160 rfl (by decide +kernel)
  have v162 : B.Cell (digits [12,0,0,13,1,1]) false 1458 := B.mul v160 v161 rfl
  have v163 : B.Cell (digits [0,0,12,0,0,13,1,1,1,1]) false 1574 := charged B (digits [0,0]) v162 rfl (by decide +kernel)
  have v164 : B.Cell (digits [12,0,0,0,0,13,1,1,1,1]) false 3032 := B.mul v162 v163 rfl
  have v165 : B.Cell (digits [0,0,0,0,12,0,0,0,0,13,1,1,1,1,1,1,1,1]) false 3264 := charged B
        (digits [0,0,0,0]) v164 rfl (by decide +kernel)
  have v166 : B.Cell (digits [12,0,0,0,0,0,0,0,0,13,1,1,1,1,1,1,1,1]) false 6296 := B.mul v164
        v165 rfl
  have v167 : B.Cell (digits [0,0,0,0,0,0,0,0,12,0,13,1,1,1,1,1,1,1,1,1]) false 1164 := charged B
        (digits [0,0,0,0,0,0,0,0]) v160 rfl (by decide +kernel)
  have v168 : B.Cell (digits [12,0,0,0,0,0,0,0,0,0,13,1,1,1,1,1,1,1,1,1]) false 7460 := B.mul
        v166 v167 rfl
  have v169 : B.Cell (digits [0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,13,1,1,1,1,1,1,1,1,1,1,1,1,
         1,1,1,1,1,1]) false 7982 := charged B (digits [0,0,0,0,0,0,0,0,0]) v168 rfl (by decide +kernel)
  have v170 : B.Cell (digits [12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,1,1,1,1,1,1,1,1,1,1,1,1,
         1,1,1,1,1,1]) false 15442 := B.mul v168 v169 rfl
  have v171 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,13,1,1,1,1,1,1,1,1,1,1,1,
         1,1,1,1,1,1,1,1]) false 1744 := charged B (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
        v160 rfl (by decide +kernel)
  have v172 : B.Cell (digits [12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,1,1,1,1,1,1,1,1,1,1,1,
         1,1,1,1,1,1,1,1]) false 17186 := B.mul v170 v171 rfl
  have v173 : B.Cell (digits [12,2,2,2,13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 81026 :=
        B.mul v159 v172 rfl
  have v174 : B.Cell (digits [12,2,2,2,13,3,3,3]) false 144798 := B.mul v173 v42 rfl
  have v175 : B.Cell (digits [2,4,2,2,2,5,3,3,3,3]) false 219170 := B.mul v158 v174 rfl
  have v176 : B.Cell (digits [4,2,2,2,5,3,3,3]) false 219834 := charged B (digits [3]) v175 rfl (by decide +kernel)
  have v177 : B.Cell (digits [2,2,2,4,3,3,3,5]) false 219834 := B.inv v176 rfl
  have v178 : B.Cell (digits [5,2,2,2,4,3,3,3]) false 221376 := charged B (digits [5]) v177 rfl (by decide +kernel)
  have v179 : B.Cell (digits [26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,3,3,3])
        false 1073549 := B.mul v142 v178 rfl
  have v180 : B.Cell (digits [20,2,2,2,21,3,3,3]) false 1163072 := B.mul v94 v179 rfl
  have v181 : B.Cell (digits [3,3,3,3,3,3]) false 1470454 := B.mul v79 v180 rfl
  have v182 : B.Cell (digits [2,2,2,2,2,2]) false 1470454 := B.inv v181 rfl
  have v183 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,1]) false 63830 :=
        charged B (digits [0]) v42 rfl (by decide +kernel)
  have v184 : B.Cell (digits [0,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,0,3,3,3,1])
        false 66982 := charged B (digits [0,2,2,2,1]) v44 rfl (by decide +kernel)
  have v185 : B.Cell (digits [2,2,2,0,3,3,3,1]) false 130812 := B.mul v183 v184 rfl
  have v186 : B.Cell (digits [0,2,2,2,1,3,3,3]) false 130812 := B.inv v185 rfl
  have v187 : B.Cell (digits []) false 0 := B.refl rfl
  have v188 : B.Cell (digits [6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,2,2,7]) false 217295 :=
        charged B (digits [6]) v59 rfl (by decide +kernel)
  have v189 : B.Cell (digits [7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,3,3]) false 220895 := charged B
        (digits [7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]) v60 rfl (by decide +kernel)
  have v190 : B.Cell (digits [6,3,3,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,3,3,6,2,2,2,7])
        false 223287 := charged B (digits [6,3,3,3,7]) v189 rfl (by decide +kernel)
  have v191 : B.Cell (digits [3,3,3,6,2,2,2,7]) false 440582 := B.mul v188 v190 rfl
  have v192 : B.Cell (digits [6,2,2,2,7,3,3,3]) false 442574 := charged B (digits [2,2,2]) v191 rfl (by decide +kernel)
  have v193 : B.Cell (digits [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,3,3,9]) false 553260 :=
        charged B (digits [8]) v138 rfl (by decide +kernel)
  have v194 : B.Cell (digits [2,2,2,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]) false 553192 :=
        B.inv v138 rfl
  have v195 : B.Cell (digits [9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,2,2]) false 554484 :=
        charged B (digits [9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]) v194 rfl (by decide +kernel)
  have v196 : B.Cell (digits [8,2,2,2,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2,2,2,8,3,3,3,9])
        false 556612 := charged B (digits [8,2,2,2,9]) v195 rfl (by decide +kernel)
  have v197 : B.Cell (digits [2,2,2,8,3,3,3,9]) false 1109872 := B.mul v193 v196 rfl
  have v198 : B.Cell (digits [8,2,2,2,9,3,3,3]) false 1109872 := B.inv v197 rfl
  have v199 : B.Cell (digits [10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,3,3,3,
         11]) false 678333 := charged B (digits [10]) v140 rfl (by decide +kernel)
  have v200 : B.Cell (digits [2,2,2,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11])
        false 677669 := B.inv v140 rfl
  have v201 : B.Cell (digits [11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,2,2,2])
        false 690285 := charged B (digits
        [11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]) v200 rfl (by decide +kernel)
  have v202 : B.Cell (digits [10,2,2,2,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,
         11,2,2,2,10,3,3,3,11]) false 693605 := charged B (digits [10,2,2,2,11]) v201 rfl (by decide +kernel)
  have v203 : B.Cell (digits [2,2,2,10,3,3,3,11]) false 1371938 := B.mul v199 v202 rfl
  have v204 : B.Cell (digits [10,2,2,2,11,3,3,3]) false 1371938 := B.inv v203 rfl
  have v205 : B.Cell (digits [14,16,4,17]) false 7845 := charged B (digits [14]) v148 rfl (by decide +kernel)
  have v206 : B.Cell (digits [16,5,17,15]) false 7845 := B.inv v205 rfl
  have v207 : B.Cell (digits [15,16,5,17]) false 7903 := charged B (digits [15]) v206 rfl (by decide +kernel)
  have v208 : B.Cell (digits [16,5,17,2,2,2,15,16,5,17,3,3,3,16,4,17]) false 13437 := charged B
        (digits [16,5,17,2,2,2]) v207 rfl (by decide +kernel)
  have v209 : B.Cell (digits [14,2,2,2,15,16,5,17,3,3,3,16,4,17]) false 21282 := B.mul v205 v208 rfl
  have v210 : B.Cell (digits [2,2,2,5,3,3,3,4]) false 225360 := charged B (digits [2,2,2,5,3,3,3])
        v176 rfl (by decide +kernel)
  have v211 : B.Cell (digits [16,2,2,2,5,3,3,3,4,17]) false 226360 := charged B (digits [16]) v210 rfl (by decide +kernel)
  have v212 : B.Cell (digits [2,2,2,16,5,3,3,3,4,17]) false 287818 := B.mul v55 v211 rfl
  have v213 : B.Cell (digits [16,2,2,2,17,3,3,3]) false 61458 := B.inv v55 rfl
  have v214 : B.Cell (digits [2,2,2,17,3,3,3,16]) false 66442 := charged B (digits [2,2,2,17,3,3,3])
        v213 rfl (by decide +kernel)
  have v215 : B.Cell (digits [16,5,2,2,2,17,3,3,3,16,4,17]) false 68984 := charged B (digits [16,5])
        v214 rfl (by decide +kernel)
  have v216 : B.Cell (digits [2,2,2,16,5,17,3,3,3,16,4,17]) false 356802 := B.mul v212 v215 rfl
  have v217 : B.Cell (digits [16,5,17,2,2,2,16,4,17,3,3,3]) false 356802 := B.inv v216 rfl
  have v218 : B.Cell (digits [14,2,2,2,15,3,3,3]) false 378084 := B.mul v209 v217 rfl
  have v219 : B.Cell (digits [16,2,2,2,17,3,3,3]) false 65442 := charged B (digits [2,2,2]) v57 rfl (by decide +kernel)
  have v220 : B.Cell (digits [3,3,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 38241 := charged B (digits
        [3,3,3]) v41 rfl (by decide +kernel)
  have v221 : B.Cell (digits [18,3,3,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         19]) false 38299 := charged B (digits [18]) v220 rfl (by decide +kernel)
  have v222 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,2,2,
         2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,19]) false 39671 := charged B (digits
        [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19]) v40 rfl (by decide +kernel)
  have v223 : B.Cell (digits [18,3,3,3,19,2,2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,19]) false 77970 := B.mul v221 v222 rfl
  have v224 : B.Cell (digits [18,32,19,33]) false 690 := by
    apply (good _ _).mpr
    change R 690 ((X 9) * ((X 16) * ((X 9)⁻¹ * ((X 16)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c3
  have v225 : B.Cell (digits [32,18,33,19]) false 690 := B.inv v224 rfl
  have v226 : B.Cell (digits [18,33,19,32]) false 864 := charged B (digits [18,33,19]) v225 rfl (by decide +kernel)
  have v227 : B.Cell (digits [33,18,33,19,32,32]) false 922 := charged B (digits [33]) v226 rfl (by decide +kernel)
  have v228 : B.Cell (digits [18,33,33,19,32,32]) false 1786 := B.mul v226 v227 rfl
  have v229 : B.Cell (digits [33,33,18,33,19,32,32,32]) false 980 := charged B (digits [33,33]) v226 rfl (by decide +kernel)
  have v230 : B.Cell (digits [18,33,33,33,19,32,32,32]) false 2766 := B.mul v228 v229 rfl
  have v231 : B.Cell (digits [33,33,33,18,33,19,32,32,32,32]) false 1038 := charged B (digits
        [33,33,33]) v226 rfl (by decide +kernel)
  have v232 : B.Cell (digits [18,33,33,33,33,19,32,32,32,32]) false 3804 := B.mul v230 v231 rfl
  have v233 : B.Cell (digits [33,33,33,33,18,33,19,32,32,32,32,32]) false 1096 := charged B (digits
        [33,33,33,33]) v226 rfl (by decide +kernel)
  have v234 : B.Cell (digits [18,33,33,33,33,33,19,32,32,32,32,32]) false 4900 := B.mul v232
        v233 rfl
  have v235 : B.Cell (digits [33,33,33,33,33,18,33,19,32,32,32,32,32,32]) false 1154 := charged B
        (digits [33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v236 : B.Cell (digits [18,33,33,33,33,33,33,19,32,32,32,32,32,32]) false 6054 := B.mul
        v234 v235 rfl
  have v237 : B.Cell (digits [33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32]) false 1212 :=
        charged B (digits [33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v238 : B.Cell (digits [18,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32]) false 7266 :=
        B.mul v236 v237 rfl
  have v239 : B.Cell (digits [33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32]) false 1270
        := charged B (digits [33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v240 : B.Cell (digits [18,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32]) false 8536
        := B.mul v238 v239 rfl
  have v241 : B.Cell (digits [33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32])
        false 1328 := charged B (digits [33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v242 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32])
        false 9864 := B.mul v240 v241 rfl
  have v243 : B.Cell (digits
        [33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,32]) false 1386 := charged B
        (digits [33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v244 : B.Cell (digits
        [18,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,32]) false 11250 := B.mul
        v242 v243 rfl
  have v245 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,
         32,32]) false 1444 := charged B (digits [33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v246 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,
         32,32]) false 12694 := B.mul v244 v245 rfl
  have v247 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,
         32,32,32,32]) false 1502 := charged B (digits [33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v248 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,
         32,32,32,32]) false 14196 := B.mul v246 v247 rfl
  have v249 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,
         32,32,32,32,32,32]) false 1560 := charged B (digits [33,33,33,33,33,33,33,33,33,33,33,33])
        v226 rfl (by decide +kernel)
  have v250 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,
         32,32,32,32,32,32]) false 15756 := B.mul v248 v249 rfl
  have v251 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32]) false 1618 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v252 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32]) false 17374 := B.mul v250 v251 rfl
  have v253 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32]) false 1676 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v254 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32]) false 19050 := B.mul v252 v253 rfl
  have v255 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32]) false 1734 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v256 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32]) false 20784 := B.mul v254 v255 rfl
  have v257 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 1792 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v258 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 22576 := B.mul v256 v257 rfl
  have v259 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 1850 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v260 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 24426 := B.mul v258 v259 rfl
  have v261 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 1908 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v262 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 26334 := B.mul v260 v261
        rfl
  have v263 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32]) false 1966 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v264 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32]) false 28300 := B.mul v262 v263 rfl
  have v265 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,
         19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32]) false 2024 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v266 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32]) false 30324 := B.mul v264 v265 rfl
  have v267 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,
         33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32]) false 2082 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v268 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32]) false 32406 := B.mul v266 v267 rfl
  have v269 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         18,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32]) false 2140 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v270 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32]) false 34546 := B.mul v268 v269 rfl
  have v271 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,18,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32]) false 2198 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33]) v226 rfl (by decide +kernel)
  have v272 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32]) false 36744 := B.mul v270 v271 rfl
  have v273 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,18,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32]) false 2256 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33]) v226 rfl (by decide +kernel)
  have v274 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32]) false 39000 := B.mul v272 v273 rfl
  have v275 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32]) false 2314 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33]) v226 rfl (by decide +kernel)
  have v276 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32]) false 41314 := B.mul v274 v275 rfl
  have v277 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 2372 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33]) v226 rfl (by decide +kernel)
  have v278 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 43686 := B.mul v276 v277 rfl
  have v279 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 2430 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v280 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 46116 := B.mul v278 v279 rfl
  have v281 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 2488 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v282 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 48604 := B.mul v280
        v281 rfl
  have v283 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32]) false 2546 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v284 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32]) false 51150 := B.mul v282 v283 rfl
  have v285 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32]) false 2604 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v286 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32]) false 53754 := B.mul v284 v285 rfl
  have v287 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32]) false 2662 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v288 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32]) false 56416 := B.mul v286 v287 rfl
  have v289 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32]) false 2720 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v290 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32]) false 59136 := B.mul v288 v289 rfl
  have v291 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32]) false 2778 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v292 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32]) false 61914 := B.mul v290 v291 rfl
  have v293 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32]) false 2836 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v294 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32]) false 64750 := B.mul v292 v293 rfl
  have v295 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 2894 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v296 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 67644 := B.mul v294 v295 rfl
  have v297 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 2952 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v298 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 70596 := B.mul v296 v297 rfl
  have v299 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 3010 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v300 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 73606 := B.mul v298 v299
        rfl
  have v301 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32]) false 3068 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v302 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32]) false 76674 := B.mul v300 v301 rfl
  have v303 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,
         19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32]) false 3126 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v304 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32]) false 79800 := B.mul v302 v303 rfl
  have v305 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,
         33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32]) false 3184 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v306 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32]) false 82984 := B.mul v304 v305 rfl
  have v307 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         18,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32]) false 3242 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v308 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32]) false 86226 := B.mul v306 v307 rfl
  have v309 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,18,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32]) false 3300 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33]) v226 rfl (by decide +kernel)
  have v310 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32]) false 89526 := B.mul v308 v309 rfl
  have v311 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,18,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32]) false 3358 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33]) v226 rfl (by decide +kernel)
  have v312 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32]) false 92884 := B.mul v310 v311 rfl
  have v313 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32]) false 3416 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33]) v226 rfl (by decide +kernel)
  have v314 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32]) false 96300 := B.mul v312 v313 rfl
  have v315 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 3474 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33]) v226 rfl (by decide +kernel)
  have v316 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 99774 := B.mul v314 v315 rfl
  have v317 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 3532 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v318 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 103306 := B.mul v316 v317 rfl
  have v319 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 3590 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v320 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 106896 := B.mul v318
        v319 rfl
  have v321 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32]) false 3648 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v322 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32]) false 110544 := B.mul v320 v321 rfl
  have v323 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32]) false 3706 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v324 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32]) false 114250 := B.mul v322 v323 rfl
  have v325 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32]) false 3764 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v326 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32]) false 118014 := B.mul v324 v325 rfl
  have v327 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32]) false 3822 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v328 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32]) false 121836 := B.mul v326 v327 rfl
  have v329 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32]) false 3880 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v330 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32]) false 125716 := B.mul v328 v329 rfl
  have v331 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32]) false 3938 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v332 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32]) false 129654 := B.mul v330 v331 rfl
  have v333 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 3996 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v334 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 133650 := B.mul v332 v333 rfl
  have v335 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 4054 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v336 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 137704 := B.mul v334 v335 rfl
  have v337 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,18,33,19,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 4112 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v226 rfl (by decide +kernel)
  have v338 : B.Cell (digits [18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 141816 := B.mul v336 v337
        rfl
  have v339 : B.Cell (digits [18,3,3,3,19,2,2,2]) false 219786 := B.mul v223 v338 rfl
  have v340 : B.Cell (digits [3,3,3,18,2,2,2,19]) false 219786 := B.inv v339 rfl
  have v341 : B.Cell (digits [18,2,2,2,19,3,3,3]) false 221778 := charged B (digits [2,2,2]) v340 rfl (by decide +kernel)
  have v342 : B.Cell (digits [23,8,37]) false 752 := by
    apply (good _ _).mpr
    change R 752 ((X 11)⁻¹ * ((X 4) * ((X 18)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c28
  have v343 : B.Cell (digits [36,9,22]) false 752 := B.inv v342 rfl
  have v344 : B.Cell (digits [22,36,9]) false 892 := charged B (digits [22]) v343 rfl (by decide +kernel)
  have v345 : B.Cell (digits [8,37,2,2,2,23,8,37,3,3,3,36,9]) false 2920 := charged B (digits
        [8,37,2,2,2]) v342 rfl (by decide +kernel)
  have v346 : B.Cell (digits [22,2,2,2,23,8,37,3,3,3,36,9]) false 3812 := B.mul v344 v345 rfl
  have v347 : B.Cell (digits [0,8,1,37]) false 569 := by
    apply (good _ _).mpr
    change R 569 ((X 0) * ((X 4) * ((X 0)⁻¹ * ((X 18)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c10
  have v348 : B.Cell (digits [36,0,9,1]) false 569 := B.inv v347 rfl
  have v349 : B.Cell (digits [37,0,8,1]) false 677 := charged B (digits [37]) v347 rfl (by decide +kernel)
  have v350 : B.Cell (digits [0,8,1,2,2,2,37,0,8,1,3,3,3,0,9,1]) false 2853 := charged B (digits
        [0,8,1,2,2,2]) v349 rfl (by decide +kernel)
  have v351 : B.Cell (digits [36,2,2,2,37,0,8,1,3,3,3,0,9,1]) false 3422 := B.mul v348 v350 rfl
  have v352 : B.Cell (digits [0,2,2,2,8,3,3,3,9,1]) false 1109930 := charged B (digits [0]) v197 rfl (by decide +kernel)
  have v353 : B.Cell (digits [2,2,2,0,8,3,3,3,9,1]) false 1240742 := B.mul v185 v352 rfl
  have v354 : B.Cell (digits [2,2,2,1,3,3,3,0]) false 134854 := charged B (digits [2,2,2,1,3,3,3])
        v186 rfl (by decide +kernel)
  have v355 : B.Cell (digits [0,8,2,2,2,1,3,3,3,0,9,1]) false 134980 := charged B (digits [0,8]) v354 rfl (by decide +kernel)
  have v356 : B.Cell (digits [2,2,2,0,8,1,3,3,3,0,9,1]) false 1375722 := B.mul v353 v355 rfl
  have v357 : B.Cell (digits [0,8,1,2,2,2,0,9,1,3,3,3]) false 1375722 := B.inv v356 rfl
  have v358 : B.Cell (digits [36,2,2,2,37,3,3,3]) false 1379144 := B.mul v351 v357 rfl
  have v359 : B.Cell (digits [2,2,2,37,3,3,3,36]) false 1383236 := charged B (digits
        [2,2,2,37,3,3,3]) v358 rfl (by decide +kernel)
  have v360 : B.Cell (digits [8,2,2,2,37,3,3,3,36,9]) false 1383304 := charged B (digits [8]) v359 rfl (by decide +kernel)
  have v361 : B.Cell (digits [2,2,2,8,37,3,3,3,36,9]) false 2493176 := B.mul v197 v360 rfl
  have v362 : B.Cell (digits [8,37,2,2,2,36,9,3,3,3]) false 2493176 := B.inv v361 rfl
  have v363 : B.Cell (digits [22,2,2,2,23,3,3,3]) false 2496988 := B.mul v346 v362 rfl
  have v364 : B.Cell (digits [20,22,21,25]) false 608 := by
    apply (good _ _).mpr
    change R 608 ((X 10) * ((X 11) * ((X 10)⁻¹ * ((X 12)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c14
  have v365 : B.Cell (digits [24,20,23,21]) false 608 := B.inv v364 rfl
  have v366 : B.Cell (digits [25,20,22,21]) false 804 := charged B (digits [25]) v364 rfl (by decide +kernel)
  have v367 : B.Cell (digits [20,22,21,2,2,2,25,20,22,21,3,3,3,20,23,21]) false 3052 := charged B
        (digits [20,22,21,2,2,2]) v366 rfl (by decide +kernel)
  have v368 : B.Cell (digits [24,2,2,2,25,20,22,21,3,3,3,20,23,21]) false 3660 := B.mul v365
        v367 rfl
  have v369 : B.Cell (digits [2,2,2,20,3,3,3,21]) false 1163072 := B.inv v180 rfl
  have v370 : B.Cell (digits [2,2,2,22,3,3,3,23]) false 2496988 := B.inv v363 rfl
  have v371 : B.Cell (digits [20,2,2,2,22,3,3,3,23,21]) false 2497046 := charged B (digits [20]) v370 rfl (by decide +kernel)
  have v372 : B.Cell (digits [2,2,2,20,22,3,3,3,23,21]) false 3660118 := B.mul v369 v371 rfl
  have v373 : B.Cell (digits [2,2,2,21,3,3,3,20]) false 1167114 := charged B (digits
        [2,2,2,21,3,3,3]) v180 rfl (by decide +kernel)
  have v374 : B.Cell (digits [20,22,2,2,2,21,3,3,3,20,23,21]) false 1167312 := charged B (digits
        [20,22]) v373 rfl (by decide +kernel)
  have v375 : B.Cell (digits [2,2,2,20,22,21,3,3,3,20,23,21]) false 4827430 := B.mul v372 v374 rfl
  have v376 : B.Cell (digits [20,22,21,2,2,2,20,23,21,3,3,3]) false 4827430 := B.inv v375 rfl
  have v377 : B.Cell (digits [24,2,2,2,25,3,3,3]) false 4831090 := B.mul v368 v376 rfl
  have v378 : B.Cell (digits [26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,3,3,3,
         27]) false 1073749 := charged B (digits [26]) v179 rfl (by decide +kernel)
  have v379 : B.Cell (digits [2,2,2,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27])
        false 1073549 := B.inv v179 rfl
  have v380 : B.Cell (digits [27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,2,2,2])
        false 1077349 := charged B (digits
        [27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27]) v379 rfl (by decide +kernel)
  have v381 : B.Cell (digits [26,2,2,2,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,
         27,2,2,2,26,3,3,3,27]) false 1079741 := charged B (digits [26,2,2,2,27]) v380 rfl (by decide +kernel)
  have v382 : B.Cell (digits [2,2,2,26,3,3,3,27]) false 2153490 := B.mul v378 v381 rfl
  have v383 : B.Cell (digits [26,2,2,2,27,3,3,3]) false 2153490 := B.inv v382 rfl
  have v384 : B.Cell (digits [28,22,24]) false 1014 := by
    apply (good _ _).mpr
    change R 1014 ((X 14) * ((X 11) * ((X 12) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c24
  have v385 : B.Cell (digits [25,23,29]) false 1014 := B.inv v384 rfl
  have v386 : B.Cell (digits [29,25,23]) false 1448 := charged B (digits [29]) v385 rfl (by decide +kernel)
  have v387 : B.Cell (digits [25,23,2,2,2,29,25,23,3,3,3,22,24]) false 3776 := charged B (digits
        [25,23,2,2,2]) v386 rfl (by decide +kernel)
  have v388 : B.Cell (digits [28,2,2,2,29,25,23,3,3,3,22,24]) false 4790 := B.mul v384 v387 rfl
  have v389 : B.Cell (digits [2,2,2,25,3,3,3,24]) false 4835270 := charged B (digits
        [2,2,2,25,3,3,3]) v377 rfl (by decide +kernel)
  have v390 : B.Cell (digits [2,2,2,23,3,3,3,22]) false 2501112 := charged B (digits
        [2,2,2,23,3,3,3]) v363 rfl (by decide +kernel)
  have v391 : B.Cell (digits [25,2,2,2,23,3,3,3,22,24]) false 2501308 := charged B (digits [25]) v390 rfl (by decide +kernel)
  have v392 : B.Cell (digits [2,2,2,25,23,3,3,3,22,24]) false 7336578 := B.mul v389 v391 rfl
  have v393 : B.Cell (digits [25,23,2,2,2,22,24,3,3,3]) false 7336578 := B.inv v392 rfl
  have v394 : B.Cell (digits [28,2,2,2,29,3,3,3]) false 7341368 := B.mul v388 v393 rfl
  have v395 : B.Cell (digits [27,18,26,31]) false 1640 := by
    apply (good _ _).mpr
    change R 1640 ((X 13)⁻¹ * ((X 9) * ((X 13) * ((X 15)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c26
  have v396 : B.Cell (digits [30,27,19,26]) false 1640 := B.inv v395 rfl
  have v397 : B.Cell (digits [31,27,18,26]) false 2116 := charged B (digits [31]) v395 rfl (by decide +kernel)
  have v398 : B.Cell (digits [27,18,26,2,2,2,31,27,18,26,3,3,3,27,19,26]) false 4566 := charged B
        (digits [27,18,26,2,2,2]) v397 rfl (by decide +kernel)
  have v399 : B.Cell (digits [30,2,2,2,31,27,18,26,3,3,3,27,19,26]) false 6206 := B.mul v396
        v398 rfl
  have v400 : B.Cell (digits [2,2,2,27,3,3,3,26]) false 2157674 := charged B (digits
        [2,2,2,27,3,3,3]) v383 rfl (by decide +kernel)
  have v401 : B.Cell (digits [2,2,2,18,3,3,3,19]) false 221778 := B.inv v341 rfl
  have v402 : B.Cell (digits [27,2,2,2,18,3,3,3,19,26]) false 221978 := charged B (digits [27]) v401 rfl (by decide +kernel)
  have v403 : B.Cell (digits [2,2,2,27,18,3,3,3,19,26]) false 2379652 := B.mul v400 v402 rfl
  have v404 : B.Cell (digits [27,18,2,2,2,26,3,3,3,27,19,26]) false 2153748 := charged B (digits
        [27,18]) v382 rfl (by decide +kernel)
  have v405 : B.Cell (digits [2,2,2,27,18,26,3,3,3,27,19,26]) false 4533400 := B.mul v403 v404 rfl
  have v406 : B.Cell (digits [27,18,26,2,2,2,27,19,26,3,3,3]) false 4533400 := B.inv v405 rfl
  have v407 : B.Cell (digits [30,2,2,2,31,3,3,3]) false 4539606 := B.mul v399 v406 rfl
  have v408 : B.Cell (digits [32,3,3,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 38299 := charged B (digits
        [32]) v220 rfl (by decide +kernel)
  have v409 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,2,2,2]) false 38241 := B.inv v220 rfl
  have v410 : B.Cell (digits [32,3,3,3,33,2,2,2]) false 76540 := B.mul v408 v409 rfl
  have v411 : B.Cell (digits [3,3,3,32,2,2,2,33]) false 76540 := B.inv v410 rfl
  have v412 : B.Cell (digits [32,2,2,2,33,3,3,3]) false 78532 := charged B (digits [2,2,2]) v411 rfl (by decide +kernel)
  have v413 : B.Cell (digits [35,0,0,0]) false 1272 := charged B (digits [35]) v29 rfl (by decide +kernel)
  have v414 : B.Cell (digits [0,0,0,2,2,2,35,0,0,0,3,3,3,1,1,1]) false 3438 := charged B (digits
        [0,0,0,2,2,2]) v413 rfl (by decide +kernel)
  have v415 : B.Cell (digits [34,2,2,2,35,0,0,0,3,3,3,1,1,1]) false 4414 := B.mul v30 v414 rfl
  have v416 : B.Cell (digits [32,32,32,32,32,32,32,32,32,2,2,2,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 36771 := charged B (digits
        [32,32,32,32,32,32,32,32,32]) v40 rfl (by decide +kernel)
  have v417 : B.Cell (digits [0,0,0,2,2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 39798 := B.mul v32 v416 rfl
  have v418 : B.Cell (digits [32,32,32,32,32,32,32,32,32,1,1,1]) false 3027 := B.inv v32 rfl
  have v419 : B.Cell (digits [1,1,1,32,32,32,32,32,32,32,32,32]) false 3201 := charged B (digits
        [1,1,1]) v418 rfl (by decide +kernel)
  have v420 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,1,1,1,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 7029 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32]) v419 rfl (by decide +kernel)
  have v421 : B.Cell (digits [0,0,0,2,2,2,1,1,1,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33]) false 46827 := B.mul v417 v420 rfl
  have v422 : B.Cell (digits [0,0,0,2,2,2,1,1,1,3,3,3]) false 83076 := B.mul v421 v41 rfl
  have v423 : B.Cell (digits [34,2,2,2,35,3,3,3]) false 87490 := B.mul v415 v422 rfl
  have v424 : B.Cell (digits [4,12,5,39]) false 7856 := by
    apply (good _ _).mpr
    change R 7856 ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 19)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c18
  have v425 : B.Cell (digits [38,4,13,5]) false 7856 := B.inv v424 rfl
  have v426 : B.Cell (digits [39,4,12,5]) false 7964 := charged B (digits [39]) v424 rfl (by decide +kernel)
  have v427 : B.Cell (digits [4,12,5,2,2,2,39,4,12,5,3,3,3,4,13,5]) false 13108 := charged B (digits
        [4,12,5,2,2,2]) v426 rfl (by decide +kernel)
  have v428 : B.Cell (digits [38,2,2,2,39,4,12,5,3,3,3,4,13,5]) false 20964 := B.mul v425 v427 rfl
  have v429 : B.Cell (digits [2,2,2,12,3,3,3,13]) false 144798 := B.inv v174 rfl
  have v430 : B.Cell (digits [4,2,2,2,12,3,3,3,13,5]) false 146340 := charged B (digits [4]) v429 rfl (by decide +kernel)
  have v431 : B.Cell (digits [2,2,2,4,12,3,3,3,13,5]) false 366174 := B.mul v177 v430 rfl
  have v432 : B.Cell (digits [4,12,2,2,2,5,3,3,3,4,13,5]) false 226970 := charged B (digits [4,12])
        v210 rfl (by decide +kernel)
  have v433 : B.Cell (digits [2,2,2,4,12,5,3,3,3,4,13,5]) false 593144 := B.mul v431 v432 rfl
  have v434 : B.Cell (digits [4,12,5,2,2,2,4,13,5,3,3,3]) false 593144 := B.inv v433 rfl
  have v435 : B.Cell (digits [38,2,2,2,39,3,3,3]) false 614108 := B.mul v428 v434 rfl
  constructor
  · have b : B.Cell (digits [2,2,2,2,2,2]) false 1470454 :=
      B.rest v182 rfl (by decide)
    have v := (good _ _).mp b
    change R 1470454 ((X 1) * ((X 1) * ((X 1) * ((X 1) * ((X 1) * ((X 1) * (1))))))) 1 at v
    change R 1470454 (((X 1)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 1))) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [0,2,2,2,1,3,3,3]) false 130812 :=
      B.rest v186 rfl (by decide)
    have v := (good _ _).mp b
    change R 130812 ((X 0) * ((X 1) * ((X 1) * ((X 1) * ((X 0)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 130812 (((X 0)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 0))⁻¹ * ((X 1))⁻¹ * ((X 1))⁻¹
        * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits []) false 0 :=
      B.rest v187 rfl (by decide)
    have v := (good _ _).mp b
    change R 0 (1) 1 at v
    exact v
  · have b : B.Cell (digits [4,2,2,2,5,3,3,3]) false 219834 :=
      B.rest v176 rfl (by decide)
    have v := (good _ _).mp b
    change R 219834 ((X 2) * ((X 1) * ((X 1) * ((X 1) * ((X 2)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 219834 (((X 2)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 2))⁻¹ * ((X 1))⁻¹ * ((X 1))⁻¹
        * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [6,2,2,2,7,3,3,3]) false 442574 :=
      B.rest v192 rfl (by decide)
    have v := (good _ _).mp b
    change R 442574 ((X 3) * ((X 1) * ((X 1) * ((X 1) * ((X 3)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 442574 (((X 3)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 3))⁻¹ * ((X 1))⁻¹ * ((X 1))⁻¹
        * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [8,2,2,2,9,3,3,3]) false 1109872 :=
      B.rest v198 rfl (by decide)
    have v := (good _ _).mp b
    change R 1109872 ((X 4) * ((X 1) * ((X 1) * ((X 1) * ((X 4)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 1109872 (((X 4)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 4))⁻¹ * ((X 1))⁻¹ * ((X 1))⁻¹
        * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [10,2,2,2,11,3,3,3]) false 1371938 :=
      B.rest v204 rfl (by decide)
    have v := (good _ _).mp b
    change R 1371938 ((X 5) * ((X 1) * ((X 1) * ((X 1) * ((X 5)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 1371938 (((X 5)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 5))⁻¹ * ((X 1))⁻¹ * ((X 1))⁻¹
        * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [12,2,2,2,13,3,3,3]) false 144798 :=
      B.rest v174 rfl (by decide)
    have v := (good _ _).mp b
    change R 144798 ((X 6) * ((X 1) * ((X 1) * ((X 1) * ((X 6)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 144798 (((X 6)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 6))⁻¹ * ((X 1))⁻¹ * ((X 1))⁻¹
        * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [14,2,2,2,15,3,3,3]) false 378084 :=
      B.rest v218 rfl (by decide)
    have v := (good _ _).mp b
    change R 378084 ((X 7) * ((X 1) * ((X 1) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 378084 (((X 7)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 7))⁻¹ * ((X 1))⁻¹ * ((X 1))⁻¹
        * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [16,2,2,2,17,3,3,3]) false 65442 :=
      B.rest v219 rfl (by decide)
    have v := (good _ _).mp b
    change R 65442 ((X 8) * ((X 1) * ((X 1) * ((X 1) * ((X 8)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 65442 (((X 8)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 8))⁻¹ * ((X 1))⁻¹ * ((X 1))⁻¹
        * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [18,2,2,2,19,3,3,3]) false 221778 :=
      B.rest v341 rfl (by decide)
    have v := (good _ _).mp b
    change R 221778 ((X 9) * ((X 1) * ((X 1) * ((X 1) * ((X 9)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 221778 (((X 9)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 9))⁻¹ * ((X 1))⁻¹ * ((X 1))⁻¹
        * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [20,2,2,2,21,3,3,3]) false 1163072 :=
      B.rest v180 rfl (by decide)
    have v := (good _ _).mp b
    change R 1163072 ((X 10) * ((X 1) * ((X 1) * ((X 1) * ((X 10)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 1163072 (((X 10)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 10))⁻¹ * ((X 1))⁻¹ * ((X
        1))⁻¹ * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [22,2,2,2,23,3,3,3]) false 2496988 :=
      B.rest v363 rfl (by decide)
    have v := (good _ _).mp b
    change R 2496988 ((X 11) * ((X 1) * ((X 1) * ((X 1) * ((X 11)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 2496988 (((X 11)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 11))⁻¹ * ((X 1))⁻¹ * ((X
        1))⁻¹ * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [24,2,2,2,25,3,3,3]) false 4831090 :=
      B.rest v377 rfl (by decide)
    have v := (good _ _).mp b
    change R 4831090 ((X 12) * ((X 1) * ((X 1) * ((X 1) * ((X 12)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 4831090 (((X 12)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 12))⁻¹ * ((X 1))⁻¹ * ((X
        1))⁻¹ * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [26,2,2,2,27,3,3,3]) false 2153490 :=
      B.rest v383 rfl (by decide)
    have v := (good _ _).mp b
    change R 2153490 ((X 13) * ((X 1) * ((X 1) * ((X 1) * ((X 13)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 2153490 (((X 13)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 13))⁻¹ * ((X 1))⁻¹ * ((X
        1))⁻¹ * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [28,2,2,2,29,3,3,3]) false 7341368 :=
      B.rest v394 rfl (by decide)
    have v := (good _ _).mp b
    change R 7341368 ((X 14) * ((X 1) * ((X 1) * ((X 1) * ((X 14)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 7341368 (((X 14)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 14))⁻¹ * ((X 1))⁻¹ * ((X
        1))⁻¹ * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [30,2,2,2,31,3,3,3]) false 4539606 :=
      B.rest v407 rfl (by decide)
    have v := (good _ _).mp b
    change R 4539606 ((X 15) * ((X 1) * ((X 1) * ((X 1) * ((X 15)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 4539606 (((X 15)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 15))⁻¹ * ((X 1))⁻¹ * ((X
        1))⁻¹ * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [32,2,2,2,33,3,3,3]) false 78532 :=
      B.rest v412 rfl (by decide)
    have v := (good _ _).mp b
    change R 78532 ((X 16) * ((X 1) * ((X 1) * ((X 1) * ((X 16)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 78532 (((X 16)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 16))⁻¹ * ((X 1))⁻¹ * ((X
        1))⁻¹ * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [34,2,2,2,35,3,3,3]) false 87490 :=
      B.rest v423 rfl (by decide)
    have v := (good _ _).mp b
    change R 87490 ((X 17) * ((X 1) * ((X 1) * ((X 1) * ((X 17)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 87490 (((X 17)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 17))⁻¹ * ((X 1))⁻¹ * ((X
        1))⁻¹ * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [36,2,2,2,37,3,3,3]) false 1379144 :=
      B.rest v358 rfl (by decide)
    have v := (good _ _).mp b
    change R 1379144 ((X 18) * ((X 1) * ((X 1) * ((X 1) * ((X 18)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 1379144 (((X 18)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 18))⁻¹ * ((X 1))⁻¹ * ((X
        1))⁻¹ * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [38,2,2,2,39,3,3,3]) false 614108 :=
      B.rest v435 rfl (by decide)
    have v := (good _ _).mp b
    change R 614108 ((X 19) * ((X 1) * ((X 1) * ((X 1) * ((X 19)⁻¹ * ((X 1)⁻¹ * ((X 1)⁻¹ * ((X
        1)⁻¹ * (1))))))))) 1 at v
    change R 614108 (((X 19)) * ((X 1)) * ((X 1)) * ((X 1)) * ((X 19))⁻¹ * ((X 1))⁻¹ * ((X
        1))⁻¹ * ((X 1))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v

theorem bounds {d k : ℕ} {η : ℝ} {Z : Rect d k}
    {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Moves Z η (RushSaber.fee i) (X i) (Y i)) (he : 0 ≤ η)
    (h : RushSaber.Inputs (Bound Z η) X (-1)) :
    Costs (Bound Z η) X (-1) :=
  derive X (weightedBook m he) (-1) (Bound Z η) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) h

#print axioms bounds
end
end MIPStar.Connes.Phase3Gap.RushPeriod
