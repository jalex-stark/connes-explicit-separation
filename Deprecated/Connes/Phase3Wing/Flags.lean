import Connes.Phase3Gap.Fare
import Deprecated.Connes.Phase3Wing.Profile
import Deprecated.Connes.Phase3Wing.FareTwine

/-! Reuse the signed reductions with the sum of the actual generator
costs on each conjugating word. All subsequent bounds are kernel checked. -/
namespace MIPStar.Connes.Phase3Wing.Flags
open Phase3Gap
open Square Crest Twine Fare
open Fuse (digits)
noncomputable section
set_option maxRecDepth 32768

/-- Keep the word identity and its numeric charge as separate obligations. -/
theorem charged {G : Type} [Group G] {X : Fin 20 → G} (B : Book X FareTwine.fee)
    {u w : Fuse.Code 20} {f : Bool} {a b : ℕ} (z : Fuse.Code 20) (x : B.Cell u f a)
    (e : Fuse.clean (z++u++Fuse.back z) = Fuse.clean w)
    (c : a+2*fare FareTwine.fee z = b) : B.Cell w f b := by
  subst b
  exact B.act z x e

set_option maxHeartbeats 30000000 in
theorem derive {G : Type} [Group G] (X : Fin 20 → G) (B : Book X FareTwine.fee) (j : G)
    (R : ℕ → G → G → Prop) (good : ∀ r p, B.defect false r p ↔ R r p 1)
    (odd : ∀ r p, B.defect true r p ↔ R r p j) (h : FareTwine.Inputs R X j) :
    Profile.Large (fun i => R (i*540000)) (restore X) j ∧
    Chord.Pair (R 1920000) (restore X) j := by
  have v0 : B.Cell (digits [34,32,34,3]) false 15504 := by
    apply (good _ _).mpr
    change R 15504 ((X 17) * ((X 16) * ((X 17) * ((X 1)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c9
  have v1 : B.Cell (digits [2,35,33,35]) false 15504 := B.inv v0 rfl
  have v2 : B.Cell (digits [1,1,1,35]) false 6144 := by
    apply (good _ _).mpr
    change R 6144 ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 17)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c8
  have v3 : B.Cell (digits [34,0,0,0]) false 6144 := B.inv v2 rfl
  have v4 : B.Cell (digits [32,32,32,0]) false 5112 := by
    apply (good _ _).mpr
    change R 5112 ((X 16) * ((X 16) * ((X 16) * ((X 0) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c7
  have v5 : B.Cell (digits [1,33,33,33]) false 5112 := B.inv v4 rfl
  have v6 : B.Cell (digits [32,32,32,1,33,33,33,33,33,33]) false 6096 := charged B (digits
        [32,32,32]) v5 rfl (by decide +kernel)
  have v7 : B.Cell (digits [1,1,33,33,33,33,33,33]) false 11208 := B.mul v5 v6 rfl
  have v8 : B.Cell (digits [32,32,32,32,32,32,1,33,33,33,33,33,33,33,33,33]) false 7080 := charged B
        (digits [32,32,32,32,32,32]) v5 rfl (by decide +kernel)
  have v9 : B.Cell (digits [1,1,1,33,33,33,33,33,33,33,33,33]) false 18288 := B.mul v7 v8 rfl
  have v10 : B.Cell (digits [34,33,33,33,33,33,33,33,33,33]) false 24432 := B.mul v3 v9 rfl
  have v11 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,34,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 27712 := charged B (digits [32,32,32,32,32,32,32,32,32,32])
        v10 rfl (by decide +kernel)
  have v12 : B.Cell (digits
        [34,32,34,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 52144 := B.mul
        v10 v11 rfl
  have v13 : B.Cell (digits [2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false
        67648 := B.mul v1 v12 rfl
  have v14 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3]) false
        67648 := B.inv v13 rfl
  have v15 : B.Cell (digits [3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false
        68376 := charged B (digits [3]) v14 rfl (by decide +kernel)
  have v16 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,2,32])
        false 74208 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v13 rfl (by decide +kernel)
  have v17 : B.Cell (digits [3,33,2,32]) false 142584 := B.mul v15 v16 rfl
  have v18 : B.Cell (digits [33,3,32,2]) false 142584 := B.inv v17 rfl
  have v19 : B.Cell (digits [3,33,3,32,2,2]) false 143312 := charged B (digits [3]) v18 rfl (by decide +kernel)
  have v20 : B.Cell (digits [33,33,3,32,2,32]) false 142912 := charged B (digits [33]) v18 rfl (by decide +kernel)
  have v21 : B.Cell (digits [33,33,3,32,32,2]) false 285496 := B.mul v20 v18 rfl
  have v22 : B.Cell (digits [3,3,33,33,3,32,32,2,2,2]) false 286952 := charged B (digits [3,3]) v21 rfl (by decide +kernel)
  have v23 : B.Cell (digits [3,33,3,33,3,32,32,2,2,2]) false 430264 := B.mul v19 v22 rfl
  have v24 : B.Cell (digits [16,16,3]) false 2640 := by
    apply (good _ _).mpr
    change R 2640 ((X 8) * ((X 8) * ((X 1)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c18
  have v25 : B.Cell (digits [2,17,17]) false 2640 := B.inv v24 rfl
  have v26 : B.Cell (digits [16,2,17,17,17]) false 2968 := charged B (digits [16]) v25 rfl (by decide +kernel)
  have v27 : B.Cell (digits [16,2,17,3]) false 5608 := B.mul v26 v24 rfl
  have v28 : B.Cell (digits [16,16,2,17,3,17]) false 5936 := charged B (digits [16]) v27 rfl (by decide +kernel)
  have v29 : B.Cell (digits [2,2,17,3,17]) false 8576 := B.mul v25 v28 rfl
  have v30 : B.Cell (digits [16,2,16,2]) false 6624 := by
    apply (good _ _).mpr
    change R 6624 ((X 8) * ((X 1) * ((X 8) * ((X 1) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c10
  have v31 : B.Cell (digits [2,2,2]) false 15200 := B.mul v29 v30 rfl
  have v32 : B.Cell (digits [3,3,3]) false 15200 := B.inv v31 rfl
  have v33 : B.Cell (digits [3,33,3,33,3,32,32]) false 445464 := B.mul v23 v32 rfl
  have v34 : B.Cell (digits [0,32,32,32]) false 5440 := charged B (digits [0]) v4 rfl (by decide +kernel)
  have v35 : B.Cell (digits [33,33,33,1]) false 5440 := B.inv v34 rfl
  have v36 : B.Cell (digits [3,33,3,33,3,33,1]) false 450904 := B.mul v33 v35 rfl
  have v37 : B.Cell (digits [0,32,2,32,2,32,2]) false 450904 := B.inv v36 rfl
  have v38 : B.Cell (digits [18,0,32,2,32,2,32,2,19]) false 451232 := charged B (digits [18]) v37 rfl (by decide +kernel)
  have v39 : B.Cell (digits [1,3,33,3,33,3,33]) false 451232 := charged B (digits [1]) v36 rfl (by decide +kernel)
  have v40 : B.Cell (digits [18,3,33,3,33,3,33,19,1,3,33,3,33,3,33,18,32,2,32,2,32,2,19]) false
        455056 := charged B (digits [18,3,33,3,33,3,33,19]) v39 rfl (by decide +kernel)
  have v41 : B.Cell (digits [18,0,19,1,3,33,3,33,3,33,18,32,2,32,2,32,2,19]) false 906288 :=
        B.mul v38 v40 rfl
  have v42 : B.Cell (digits [18,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19])
        false 67976 := charged B (digits [18]) v13 rfl (by decide +kernel)
  have v43 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,3,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 75264 := charged B (digits
        [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19]) v15 rfl (by decide +kernel)
  have v44 : B.Cell (digits [18,2,19,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 143240 := B.mul v42 v43 rfl
  have v45 : B.Cell (digits [18,32,19,33]) false 3664 := by
    apply (good _ _).mpr
    change R 3664 ((X 9) * ((X 16) * ((X 9)⁻¹ * ((X 16)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c3
  have v46 : B.Cell (digits [32,18,32,19,33,33]) false 3992 := charged B (digits [32]) v45 rfl (by decide +kernel)
  have v47 : B.Cell (digits [18,32,32,19,33,33]) false 7656 := B.mul v45 v46 rfl
  have v48 : B.Cell (digits [32,32,18,32,19,33,33,33]) false 4320 := charged B (digits [32,32]) v45 rfl (by decide +kernel)
  have v49 : B.Cell (digits [18,32,32,32,19,33,33,33]) false 11976 := B.mul v47 v48 rfl
  have v50 : B.Cell (digits [32,32,32,18,32,19,33,33,33,33]) false 4648 := charged B (digits
        [32,32,32]) v45 rfl (by decide +kernel)
  have v51 : B.Cell (digits [18,32,32,32,32,19,33,33,33,33]) false 16624 := B.mul v49 v50 rfl
  have v52 : B.Cell (digits [32,32,32,32,18,32,19,33,33,33,33,33]) false 4976 := charged B (digits
        [32,32,32,32]) v45 rfl (by decide +kernel)
  have v53 : B.Cell (digits [18,32,32,32,32,32,19,33,33,33,33,33]) false 21600 := B.mul v51 v52 rfl
  have v54 : B.Cell (digits [32,32,32,32,32,18,32,19,33,33,33,33,33,33]) false 5304 := charged B
        (digits [32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v55 : B.Cell (digits [18,32,32,32,32,32,32,19,33,33,33,33,33,33]) false 26904 := B.mul v53
        v54 rfl
  have v56 : B.Cell (digits [32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33]) false 5632 :=
        charged B (digits [32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v57 : B.Cell (digits [18,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33]) false 32536 :=
        B.mul v55 v56 rfl
  have v58 : B.Cell (digits [32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33]) false 5960
        := charged B (digits [32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v59 : B.Cell (digits [18,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33]) false 38496
        := B.mul v57 v58 rfl
  have v60 : B.Cell (digits [32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33])
        false 6288 := charged B (digits [32,32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v61 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33])
        false 44784 := B.mul v59 v60 rfl
  have v62 : B.Cell (digits
        [32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,33]) false 6616 := charged B
        (digits [32,32,32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v63 : B.Cell (digits
        [18,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,33]) false 51400 := B.mul
        v61 v62 rfl
  have v64 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 6944 := charged B (digits [32,32,32,32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v65 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 58344 := B.mul v63 v64 rfl
  have v66 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 7272 := charged B (digits [32,32,32,32,32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v67 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 65616 := B.mul v65 v66 rfl
  have v68 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 7600 := charged B (digits [32,32,32,32,32,32,32,32,32,32,32,32])
        v45 rfl (by decide +kernel)
  have v69 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 73216 := B.mul v67 v68 rfl
  have v70 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 7928 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v71 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 81144 := B.mul v69 v70 rfl
  have v72 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 8256 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v73 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 89400 := B.mul v71 v72 rfl
  have v74 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 8584 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v75 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 97984 := B.mul v73 v74 rfl
  have v76 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 8912 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v77 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 106896 := B.mul v75 v76 rfl
  have v78 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 9240 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v79 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 116136 := B.mul v77 v78 rfl
  have v80 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 9568 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl (by decide +kernel)
  have v81 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 125704 := B.mul v79 v80 rfl
  have v82 : B.Cell (digits [18,2,19,3]) false 268944 := B.mul v44 v81 rfl
  have v83 : B.Cell (digits [2,18,3,19]) false 268944 := B.inv v82 rfl
  have v84 : B.Cell (digits [18,3,19,2]) false 270328 := charged B (digits [18,3,19]) v83 rfl (by decide +kernel)
  have v85 : B.Cell (digits [32,18,33,19]) false 3664 := B.inv v45 rfl
  have v86 : B.Cell (digits [18,33,19,32]) false 4648 := charged B (digits [18,33,19]) v85 rfl (by decide +kernel)
  have v87 : B.Cell (digits [3,18,33,19,32,2]) false 5376 := charged B (digits [3]) v86 rfl (by decide +kernel)
  have v88 : B.Cell (digits [18,3,33,19,32,2]) false 275704 := B.mul v84 v87 rfl
  have v89 : B.Cell (digits [3,33,18,3,33,19,32,2,32,2]) false 276760 := charged B (digits [3,33])
        v88 rfl (by decide +kernel)
  have v90 : B.Cell (digits [18,3,33,3,33,19,32,2,32,2]) false 552464 := B.mul v88 v89 rfl
  have v91 : B.Cell (digits [3,33,3,33,18,3,33,19,32,2,32,2,32,2]) false 277816 := charged B (digits
        [3,33,3,33]) v88 rfl (by decide +kernel)
  have v92 : B.Cell (digits [18,3,33,3,33,3,33,19,32,2,32,2,32,2]) false 830280 := B.mul v90 v91 rfl
  have v93 : B.Cell (digits [18,0,19,1]) false 1736568 := B.mul v41 v92 rfl
  have v94 : B.Cell (digits [0,18,1,19]) false 1736568 := B.inv v93 rfl
  have v95 : B.Cell (digits [19,0,18,1]) false 1736896 := charged B (digits [19]) v94 rfl (by decide +kernel)
  have v96 : B.Cell (digits [18,21,5,2,19,0,18,1,3,4,20,19]) false 1739488 := charged B (digits
        [18,21,5,2]) v95 rfl (by decide +kernel)
  have v97 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 11672 := charged B (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v34 rfl (by decide +kernel)
  have v98 : B.Cell (digits [2,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 79320 :=
        B.mul v13 v97 rfl
  have v99 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3,32,32,32]) false
        73624 := charged B (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v15 rfl (by decide +kernel)
  have v100 : B.Cell (digits [2,0,3,32,32,32]) false 152944 := B.mul v98 v99 rfl
  have v101 : B.Cell (digits [2,0,3,1]) false 158384 := B.mul v100 v35 rfl
  have v102 : B.Cell (digits [21,5,2,0,3,1,4,20]) false 159920 := charged B (digits [21,5]) v101 rfl (by decide +kernel)
  have v103 : B.Cell (digits [16,4,17,14]) false 3896 := by
    apply (good _ _).mpr
    change R 3896 ((X 8) * ((X 2) * ((X 8)⁻¹ * ((X 7) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c20
  have v104 : B.Cell (digits [17,17,2]) false 3296 := charged B (digits [17,17]) v25 rfl (by decide +kernel)
  have v105 : B.Cell (digits [2,0,17,17,2,1,3]) false 4352 := charged B (digits [2,0]) v104 rfl (by decide +kernel)
  have v106 : B.Cell (digits [16,16,0,17,17,2,1,3]) false 6992 := B.mul v24 v105 rfl
  have v107 : B.Cell (digits [16,16,0,17,17,1]) false 165376 := B.mul v106 v101 rfl
  have v108 : B.Cell (digits [16,6,17,0]) false 4872 := by
    apply (good _ _).mpr
    change R 4872 ((X 8) * ((X 3) * ((X 8)⁻¹ * ((X 0) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c5
  have v109 : B.Cell (digits [1,16,7,17]) false 4872 := B.inv v108 rfl
  have v110 : B.Cell (digits [16,7,17,1]) false 5856 := charged B (digits [16,7,17]) v109 rfl (by decide +kernel)
  have v111 : B.Cell (digits [0,16,6,17]) false 5856 := B.inv v110 rfl
  have v112 : B.Cell (digits [16,16,0,17,6,17]) false 171232 := B.mul v107 v111 rfl
  have v113 : B.Cell (digits [16,0,17,6]) false 171560 := charged B (digits [17]) v112 rfl (by decide +kernel)
  have v114 : B.Cell (digits [15,16,0,17,6,14]) false 171888 := charged B (digits [15]) v113 rfl (by decide +kernel)
  have v115 : B.Cell (digits [16,4,0,17,6,14]) false 175784 := B.mul v103 v114 rfl
  have v116 : B.Cell (digits [15,16,5,17]) false 3896 := B.inv v103 rfl
  have v117 : B.Cell (digits [16,5,17,15]) false 5760 := charged B (digits [16,5,17]) v116 rfl (by decide +kernel)
  have v118 : B.Cell (digits [15,7,16,5,17,15,6,14]) false 6416 := charged B (digits [15,7]) v117 rfl (by decide +kernel)
  have v119 : B.Cell (digits [16,4,0,5,17,15,6,14]) false 182200 := B.mul v115 v118 rfl
  have v120 : B.Cell (digits [7,16,1,17]) false 171560 := B.inv v113 rfl
  have v121 : B.Cell (digits [16,1,17,7]) false 172544 := charged B (digits [16,1,17]) v120 rfl (by decide +kernel)
  have v122 : B.Cell (digits [15,7,14,16,1,17,7,15,6,14]) false 173528 := charged B (digits
        [15,7,14]) v121 rfl (by decide +kernel)
  have v123 : B.Cell (digits [16,4,0,5,1,17,7,15,6,14]) false 355728 := B.mul v119 v122 rfl
  have v124 : B.Cell (digits [4,12,5,39]) false 8688 := by
    apply (good _ _).mpr
    change R 8688 ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 19)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c19
  have v125 : B.Cell (digits [14,39,12]) false 2400 := by
    apply (good _ _).mpr
    change R 2400 ((X 7) * ((X 19)⁻¹ * ((X 6) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c30
  have v126 : B.Cell (digits [12,14,39]) false 2968 := charged B (digits [12]) v125 rfl (by decide +kernel)
  have v127 : B.Cell (digits [14,12,14,39,15]) false 3296 := charged B (digits [14]) v126 rfl (by decide +kernel)
  have v128 : B.Cell (digits [38,15,13]) false 2968 := B.inv v126 rfl
  have v129 : B.Cell (digits [15,13,38]) false 3864 := charged B (digits [15,13]) v128 rfl (by decide +kernel)
  have v130 : B.Cell (digits [14,38,15,15,13,38,14,39,15]) false 4848 := charged B (digits
        [14,38,15]) v129 rfl (by decide +kernel)
  have v131 : B.Cell (digits [14,12,15,13,38,14,39,15]) false 8144 := B.mul v127 v130 rfl
  have v132 : B.Cell (digits [14,39,15,38]) false 3664 := by
    apply (good _ _).mpr
    change R 3664 ((X 7) * ((X 19)⁻¹ * ((X 7)⁻¹ * ((X 19) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c21
  have v133 : B.Cell (digits [39,14,38,15]) false 3664 := B.inv v132 rfl
  have v134 : B.Cell (digits [14,38,15,39]) false 3992 := charged B (digits [38]) v133 rfl (by decide +kernel)
  have v135 : B.Cell (digits [14,12,15,13]) false 12136 := B.mul v131 v134 rfl
  have v136 : B.Cell (digits [14,12,39]) false 15104 := B.mul v135 v126 rfl
  have v137 : B.Cell (digits [38,13,15]) false 15104 := B.inv v136 rfl
  have v138 : B.Cell (digits [4,12,5,13,15]) false 23792 := B.mul v124 v137 rfl
  have v139 : B.Cell (digits [14,12,4,13,5]) false 23792 := B.inv v138 rfl
  have v140 : B.Cell (digits [12,4,13,5,14]) false 27344 := charged B (digits [12,4,13,5]) v139 rfl (by decide +kernel)
  have v141 : B.Cell (digits [14,6,12,4,13,5,14,7,15]) false 28000 := charged B (digits [14,6]) v140 rfl (by decide +kernel)
  have v142 : B.Cell (digits [4,12,5,13,6,12,4,13,5,14,7,15]) false 51792 := B.mul v138 v141 rfl
  have v143 : B.Cell (digits [14,6,15,4,12,5,13,7,12,4,13,5]) false 51792 := B.inv v142 rfl
  have v144 : B.Cell (digits [15,16,6,17,0,14]) false 5200 := charged B (digits [15]) v108 rfl (by decide +kernel)
  have v145 : B.Cell (digits [16,4,6,17,0,14]) false 9096 := B.mul v103 v144 rfl
  have v146 : B.Cell (digits [15,1,16,5,17,15,0,14]) false 6416 := charged B (digits [15,1]) v117 rfl (by decide +kernel)
  have v147 : B.Cell (digits [16,4,6,5,17,15,0,14]) false 15512 := B.mul v145 v146 rfl
  have v148 : B.Cell (digits [15,1,14,16,7,17,1,15,0,14]) false 6840 := charged B (digits [15,1,14])
        v110 rfl (by decide +kernel)
  have v149 : B.Cell (digits [16,4,6,5,7,17,1,15,0,14]) false 22352 := B.mul v147 v148 rfl
  have v150 : B.Cell (digits [14,0,15,1]) false 3904 := by
    apply (good _ _).mpr
    change R 3904 ((X 7) * ((X 0) * ((X 7)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c17
  have v151 : B.Cell (digits [15,1,14,0]) false 4560 := charged B (digits [1,15]) v150 rfl (by decide +kernel)
  have v152 : B.Cell (digits [16,4,6,5,7,17]) false 26912 := B.mul v149 v151 rfl
  have v153 : B.Cell (digits [4,6,5,7]) false 27240 := charged B (digits [17]) v152 rfl (by decide +kernel)
  have v154 : B.Cell (digits [6,4,7,5]) false 27240 := B.inv v153 rfl
  have v155 : B.Cell (digits [2,4,17,17,2,5,3]) false 5232 := charged B (digits [2,4]) v104 rfl (by decide +kernel)
  have v156 : B.Cell (digits [16,16,4,17,17,2,5,3]) false 7872 := B.mul v24 v155 rfl
  have v157 : B.Cell (digits [2,4,3,16,16,5,17,17]) false 7872 := B.inv v156 rfl
  have v158 : B.Cell (digits [16,16,4,17,14,17]) false 4224 := charged B (digits [16]) v103 rfl (by decide +kernel)
  have v159 : B.Cell (digits [2,4,3,16,14,17]) false 12096 := B.mul v157 v158 rfl
  have v160 : B.Cell (digits [16,14,17,12]) false 2608 := by
    apply (good _ _).mpr
    change R 2608 ((X 8) * ((X 7) * ((X 8)⁻¹ * ((X 6) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c16
  have v161 : B.Cell (digits [13,16,15,17]) false 2608 := B.inv v160 rfl
  have v162 : B.Cell (digits [16,15,17,13]) false 3592 := charged B (digits [16,15,17]) v161 rfl (by decide +kernel)
  have v163 : B.Cell (digits [2,4,3,13]) false 15688 := B.mul v159 v162 rfl
  have v164 : B.Cell (digits [2,6,17,17,2,7,3]) false 4352 := charged B (digits [2,6]) v104 rfl (by decide +kernel)
  have v165 : B.Cell (digits [16,16,6,17,17,2,7,3]) false 6992 := B.mul v24 v164 rfl
  have v166 : B.Cell (digits [2,6,3,16,16,7,17,17]) false 6992 := B.inv v165 rfl
  have v167 : B.Cell (digits [16,16,6,17,0,17]) false 5200 := charged B (digits [16]) v108 rfl (by decide +kernel)
  have v168 : B.Cell (digits [2,6,3,16,0,17]) false 12192 := B.mul v166 v167 rfl
  have v169 : B.Cell (digits [2,6,3,7]) false 184736 := B.mul v168 v121 rfl
  have v170 : B.Cell (digits [12,2,6,3,7,13]) false 185304 := charged B (digits [12]) v169 rfl (by decide +kernel)
  have v171 : B.Cell (digits [2,4,6,3,7,13]) false 200992 := B.mul v163 v170 rfl
  have v172 : B.Cell (digits [12,2,5,3]) false 15688 := B.inv v163 rfl
  have v173 : B.Cell (digits [2,5,3,12]) false 18352 := charged B (digits [2,5,3]) v172 rfl (by decide +kernel)
  have v174 : B.Cell (digits [12,6,2,5,3,12,7,13]) false 19248 := charged B (digits [12,6]) v173 rfl (by decide +kernel)
  have v175 : B.Cell (digits [2,4,6,5,3,12,7,13]) false 220240 := B.mul v171 v174 rfl
  have v176 : B.Cell (digits [6,2,7,3]) false 184736 := B.inv v169 rfl
  have v177 : B.Cell (digits [2,7,3,6]) false 186520 := charged B (digits [2,7,3]) v176 rfl (by decide +kernel)
  have v178 : B.Cell (digits [12,6,13,2,7,3,6,12,7,13]) false 187984 := charged B (digits [12,6,13])
        v177 rfl (by decide +kernel)
  have v179 : B.Cell (digits [2,4,6,5,7,3,6,12,7,13]) false 408224 := B.mul v175 v178 rfl
  have v180 : B.Cell (digits [12,6,13,7,2,6,4,7,5,3]) false 408224 := B.inv v179 rfl
  have v181 : B.Cell (digits [2,4,6,5,7,3]) false 27968 := charged B (digits [2]) v153 rfl (by decide +kernel)
  have v182 : B.Cell (digits [12,6,13,7]) false 436192 := B.mul v180 v181 rfl
  have v183 : B.Cell (digits [6,12,7,13]) false 436192 := B.inv v182 rfl
  have v184 : B.Cell (digits [4,6,12,7,13,5]) false 437400 := charged B (digits [4]) v183 rfl (by decide +kernel)
  have v185 : B.Cell (digits [6,4,12,7,13,5]) false 464640 := B.mul v154 v184 rfl
  have v186 : B.Cell (digits [6,5,7,4]) false 29104 := charged B (digits [6,5,7]) v153 rfl (by decide +kernel)
  have v187 : B.Cell (digits [4,12,6,5,7,4,13,5]) false 30880 := charged B (digits [4,12]) v186 rfl (by decide +kernel)
  have v188 : B.Cell (digits [6,4,12,5,7,4,13,5]) false 495520 := B.mul v185 v187 rfl
  have v189 : B.Cell (digits [6,13,7,12]) false 437416 := charged B (digits [6,13,7]) v182 rfl (by decide +kernel)
  have v190 : B.Cell (digits [4,12,5,6,13,7,12,4,13,5]) false 440400 := charged B (digits [4,12,5])
        v189 rfl (by decide +kernel)
  have v191 : B.Cell (digits [6,4,12,5,13,7,12,4,13,5]) false 935920 := B.mul v188 v190 rfl
  have v192 : B.Cell (digits [4,12,5,13,6,12,4,13,5,7]) false 935920 := B.inv v191 rfl
  have v193 : B.Cell (digits [14,6,15,7]) false 987712 := B.mul v143 v192 rfl
  have v194 : B.Cell (digits [15,7,14,6]) false 988368 := charged B (digits [7,15]) v193 rfl (by decide +kernel)
  have v195 : B.Cell (digits [16,4,0,5,1,17]) false 1344096 := B.mul v123 v194 rfl
  have v196 : B.Cell (digits [4,0,5,1]) false 1344424 := charged B (digits [17]) v195 rfl (by decide +kernel)
  have v197 : B.Cell (digits [0,4,1,5]) false 1344424 := B.inv v196 rfl
  have v198 : B.Cell (digits [5,0,4,1]) false 1345632 := charged B (digits [5]) v197 rfl (by decide +kernel)
  have v199 : B.Cell (digits [21,5,0,4,1,20]) false 1345960 := charged B (digits [21]) v198 rfl (by decide +kernel)
  have v200 : B.Cell (digits [21,5,2,0,3,4,1,20]) false 1505880 := B.mul v102 v199 rfl
  have v201 : B.Cell (digits [20,6,21,1]) false 5112 := by
    apply (good _ _).mpr
    change R 5112 ((X 10) * ((X 3) * ((X 10)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c0
  have v202 : B.Cell (digits [0,20,7,21]) false 5112 := B.inv v201 rfl
  have v203 : B.Cell (digits [21,0,20,7]) false 5440 := charged B (digits [21]) v202 rfl (by decide +kernel)
  have v204 : B.Cell (digits [21,5,2,0,3,4,20,7]) false 1511320 := B.mul v200 v203 rfl
  have v205 : B.Cell (digits [18,21,5,2,0,3,4,20,7,19]) false 1511648 := charged B (digits [18]) v204 rfl (by decide +kernel)
  have v206 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,7,19]) false 3251136 := B.mul v96 v205 rfl
  have v207 : B.Cell (digits [18,6,19,7]) false 3664 := by
    apply (good _ _).mpr
    change R 3664 ((X 9) * ((X 3) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c13
  have v208 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 3254800 := B.mul v206 v207 rfl
  have v209 : B.Cell (digits [6,18,7,19]) false 3664 := B.inv v207 rfl
  have v210 : B.Cell (digits [19,6,18,7]) false 3992 := charged B (digits [19]) v209 rfl (by decide +kernel)
  have v211 : B.Cell (digits [18,21,5,2,19,6,18,7,3,4,20,19]) false 6584 := charged B (digits
        [18,21,5,2]) v210 rfl (by decide +kernel)
  have v212 : B.Cell (digits [21,5,2,6,3,7,4,20]) false 186272 := charged B (digits [21,5]) v169 rfl (by decide +kernel)
  have v213 : B.Cell (digits [5,6,4,7]) false 28448 := charged B (digits [5]) v154 rfl (by decide +kernel)
  have v214 : B.Cell (digits [21,5,6,4,7,20]) false 28776 := charged B (digits [21]) v213 rfl (by decide +kernel)
  have v215 : B.Cell (digits [21,5,2,6,3,4,7,20]) false 215048 := B.mul v212 v214 rfl
  have v216 : B.Cell (digits [20,8,21,7]) false 3488 := by
    apply (good _ _).mpr
    change R 3488 ((X 10) * ((X 4) * ((X 10)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c1
  have v217 : B.Cell (digits [6,20,9,21]) false 3488 := B.inv v216 rfl
  have v218 : B.Cell (digits [21,6,20,9]) false 3816 := charged B (digits [21]) v217 rfl (by decide +kernel)
  have v219 : B.Cell (digits [21,5,2,6,3,4,20,9]) false 218864 := B.mul v215 v218 rfl
  have v220 : B.Cell (digits [18,21,5,2,6,3,4,20,9,19]) false 219192 := charged B (digits [18]) v219 rfl (by decide +kernel)
  have v221 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,9,19]) false 225776 := B.mul v211 v220 rfl
  have v222 : B.Cell (digits [18,8,19,9]) false 7240 := by
    apply (good _ _).mpr
    change R 7240 ((X 9) * ((X 4) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c14
  have v223 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 233016 := B.mul v221 v222 rfl
  have v224 : B.Cell (digits []) false 0 := B.refl rfl
  have v225 : B.Cell (digits [18,1,19,0]) false 1737552 := charged B (digits [18,1,19]) v94 rfl (by decide +kernel)
  have v226 : B.Cell (digits [2,18,1,19,0,3]) false 1738280 := charged B (digits [2]) v225 rfl (by decide +kernel)
  have v227 : B.Cell (digits [18,2,1,19,0,3]) false 2007224 := B.mul v82 v226 rfl
  have v228 : B.Cell (digits [2,1,18,1,19,0,0,3]) false 1738608 := charged B (digits [2,1]) v225 rfl (by decide +kernel)
  have v229 : B.Cell (digits [18,2,1,1,19,0,0,3]) false 3745832 := B.mul v227 v228 rfl
  have v230 : B.Cell (digits [2,1,1,18,1,19,0,0,0,3]) false 1738936 := charged B (digits [2,1,1])
        v225 rfl (by decide +kernel)
  have v231 : B.Cell (digits [18,2,1,1,1,19,0,0,0,3]) false 5484768 := B.mul v229 v230 rfl
  have v232 : B.Cell (digits [2,1,1,1,18,1,19,0,0,0,0,3]) false 1739264 := charged B (digits
        [2,1,1,1]) v225 rfl (by decide +kernel)
  have v233 : B.Cell (digits [18,2,1,1,1,1,19,0,0,0,0,3]) false 7224032 := B.mul v231 v232 rfl
  have v234 : B.Cell (digits [2,1,1,1,1,18,1,19,0,0,0,0,0,3]) false 1739592 := charged B (digits
        [2,1,1,1,1]) v225 rfl (by decide +kernel)
  have v235 : B.Cell (digits [18,2,1,1,1,1,1,19,0,0,0,0,0,3]) false 8963624 := B.mul v233 v234 rfl
  have v236 : B.Cell (digits [2,1,1,1,1,1,18,1,19,0,0,0,0,0,0,3]) false 1739920 := charged B (digits
        [2,1,1,1,1,1]) v225 rfl (by decide +kernel)
  have v237 : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 10703544 := B.mul v235
        v236 rfl
  have v238 : B.Cell (digits [2,1,1,1,1,1,1,18,0,0,0,0,0,0,3,19]) false 10703544 := B.inv v237 rfl
  have v239 : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 10703872 := charged B (digits
        [19]) v238 rfl (by decide +kernel)
  have v240 : B.Cell (digits [2,8,3,11]) false 12592 := by
    apply (good _ _).mpr
    change R 12592 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c4
  have v241 : B.Cell (digits [0,2,1,3]) false 158384 := B.inv v101 rfl
  have v242 : B.Cell (digits [2,1,3,0]) false 160168 := charged B (digits [2,1,3]) v241 rfl (by decide +kernel)
  have v243 : B.Cell (digits [1,2,1,3,0,0]) false 160496 := charged B (digits [1]) v242 rfl (by decide +kernel)
  have v244 : B.Cell (digits [2,1,1,3,0,0]) false 320664 := B.mul v242 v243 rfl
  have v245 : B.Cell (digits [1,1,2,1,3,0,0,0]) false 160824 := charged B (digits [1,1]) v242 rfl (by decide +kernel)
  have v246 : B.Cell (digits [2,1,1,1,3,0,0,0]) false 481488 := B.mul v244 v245 rfl
  have v247 : B.Cell (digits [1,1,1,2,1,3,0,0,0,0]) false 161152 := charged B (digits [1,1,1]) v242 rfl (by decide +kernel)
  have v248 : B.Cell (digits [2,1,1,1,1,3,0,0,0,0]) false 642640 := B.mul v246 v247 rfl
  have v249 : B.Cell (digits [1,1,1,1,2,1,3,0,0,0,0,0]) false 161480 := charged B (digits [1,1,1,1])
        v242 rfl (by decide +kernel)
  have v250 : B.Cell (digits [2,1,1,1,1,1,3,0,0,0,0,0]) false 804120 := B.mul v248 v249 rfl
  have v251 : B.Cell (digits [1,1,1,1,1,2,1,3,0,0,0,0,0,0]) false 161808 := charged B (digits
        [1,1,1,1,1]) v242 rfl (by decide +kernel)
  have v252 : B.Cell (digits [2,1,1,1,1,1,1,3,0,0,0,0,0,0]) false 965928 := B.mul v250 v251 rfl
  have v253 : B.Cell (digits [1,1,1,1,1,1,2,0,0,0,0,0,0,3]) false 965928 := B.inv v252 rfl
  have v254 : B.Cell (digits [2,1,1,1,1,1,1,2,0,0,0,0,0,0,3,3]) false 966656 := charged B (digits
        [2]) v253 rfl (by decide +kernel)
  have v255 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,3,0,0,0,0,0,0]) false 967896
        := charged B (digits [1,1,1,1,1,1]) v253 rfl (by decide +kernel)
  have v256 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3]) false 1933824
        := B.mul v255 v253 rfl
  have v257 : B.Cell (digits [2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 1935280 := charged B (digits [2,2]) v256 rfl (by decide +kernel)
  have v258 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 2901936 := B.mul v254 v257 rfl
  have v259 : B.Cell (digits [3,33,3,33,3,33,0,32,2,32,2,32,2,32,2,32,2,32,2]) false 454072 :=
        charged B (digits [3,33,3,33,3,33]) v37 rfl (by decide +kernel)
  have v260 : B.Cell (digits [0,0,32,2,32,2,32,2,32,2,32,2,32,2]) false 904976 := B.mul v37 v259 rfl
  have v261 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,0,0,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2]) false 911312 := charged B (digits
        [3,33,3,33,3,33,3,33,3,33,3,33]) v260 rfl (by decide +kernel)
  have v262 : B.Cell (digits [0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2]) false 1816288 := B.mul v260 v261 rfl
  have v263 : B.Cell (digits [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,0,0,0,
         0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2]) false 1828960 := charged B (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33]) v262 rfl (by decide +kernel)
  have v264 : B.Cell (digits [0,0,0,0,0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2]) false 3645248 := B.mul v262 v263 rfl
  have v265 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,0,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2]) false 476248 := charged B (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33]) v37 rfl (by decide +kernel)
  have v266 : B.Cell (digits [0,0,0,0,0,0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2]) false 4121496 := B.mul v264 v265 rfl
  have v267 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,0,0,0,0,0,0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2]) false 4150008 := charged B (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33]) v266 rfl (by decide +kernel)
  have v268 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2]) false 8271504 := B.mul v266 v267 rfl
  have v269 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,0,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2]) false 507928 := charged B (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33]) v37 rfl (by decide +kernel)
  have v270 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2]) false 8779432 := B.mul v268 v269 rfl
  have v271 : B.Cell (digits [32,32,32,32,32,32,32,32,32,35]) false 24432 := B.inv v10 rfl
  have v272 : B.Cell (digits [35,32,32,32,32,32,32,32,32,32]) false 26440 := charged B (digits [35])
        v271 rfl (by decide +kernel)
  have v273 : B.Cell (digits [33,33,33,33,33,33,33,33,33,3,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 71328 := charged B (digits
        [33,33,33,33,33,33,33,33,33]) v15 rfl (by decide +kernel)
  have v274 : B.Cell (digits [35,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32]) false 97768 := B.mul v272 v273 rfl
  have v275 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,34,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32]) false 33616 := charged B (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) v10 rfl (by decide +kernel)
  have v276 : B.Cell (digits
        [35,3,34,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 131384 := B.mul
        v274 v275 rfl
  have v277 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,2])
        false 68376 := B.inv v15 rfl
  have v278 : B.Cell (digits [35,3,34,2]) false 199760 := B.mul v276 v277 rfl
  have v279 : B.Cell (digits [35,33,35,2]) false 16232 := charged B (digits [3]) v1 rfl (by decide +kernel)
  have v280 : B.Cell (digits [3,35,33,35,2,2]) false 16960 := charged B (digits [3]) v279 rfl (by decide +kernel)
  have v281 : B.Cell (digits [35,3,33,35,2,2]) false 216720 := B.mul v278 v280 rfl
  have v282 : B.Cell (digits [35,3,33,35,3]) false 231920 := B.mul v281 v32 rfl
  have v283 : B.Cell (digits [2,34,32,2,34]) false 231920 := B.inv v282 rfl
  have v284 : B.Cell (digits [35,1,1,1]) false 8152 := charged B (digits [35]) v2 rfl (by decide +kernel)
  have v285 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2]) false 457240 := charged B (digits [3,33,3,33,3,33,3,33,3,33,3,33]) v37 rfl (by decide +kernel)
  have v286 : B.Cell (digits [0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2]) false 1362216
        := B.mul v260 v285 rfl
  have v287 : B.Cell (digits [35,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2]) false 1370368 :=
        B.mul v284 v286 rfl
  have v288 : B.Cell (digits [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,35,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2]) false 1380928 := charged B (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33]) v287 rfl (by decide +kernel)
  have v289 : B.Cell (digits [35,3,33,35,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2]) false 2751296 := B.mul v287 v288 rfl
  have v290 : B.Cell (digits
        [2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2]) false 2983216 := B.mul v283 v289 rfl
  have v291 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2]) false 3003280 := charged B (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33]) v290 rfl (by decide +kernel)
  have v292 : B.Cell (digits
        [2,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2]) false 5986496 := B.mul v290 v291 rfl
  have v293 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2]) false 3023344 := charged B (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33]) v290 rfl (by decide +kernel)
  have v294 : B.Cell (digits [2,2,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2]) false 9009840 := B.mul v292 v293
        rfl
  have v295 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,3,3]) false 9009840 := B.inv v294 rfl
  have v296 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33]) false 9025040 := B.mul v295 v31 rfl
  have v297 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) false 17804472 := B.mul
        v270 v296 rfl
  have v298 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 17804472 := B.inv
        v297 rfl
  have v299 : B.Cell (digits [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 17819672 :=
        B.mul v31 v298 rfl
  have v300 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 20721608 :=
        B.mul v258 v299 rfl
  have v301 : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 967896 := charged B (digits
        [0,0,0,0,0,0]) v252 rfl (by decide +kernel)
  have v302 : B.Cell (digits [4,8,5,9]) false 13320 := by
    apply (good _ _).mpr
    change R 13320 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c22
  have v303 : B.Cell (digits [5,10,4,27]) false 12768 := by
    apply (good _ _).mpr
    change R 12768 ((X 2)⁻¹ * ((X 5) * ((X 2) * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c26
  have v304 : B.Cell (digits [26,5,11,4]) false 12768 := B.inv v303 rfl
  have v305 : B.Cell (digits [4,26,5,11]) false 13976 := charged B (digits [4]) v304 rfl (by decide +kernel)
  have v306 : B.Cell (digits [8,4,26,5,11,9]) false 14624 := charged B (digits [8]) v305 rfl (by decide +kernel)
  have v307 : B.Cell (digits [4,8,26,5,11,9]) false 27944 := B.mul v302 v306 rfl
  have v308 : B.Cell (digits [8,4,9,5]) false 13320 := B.inv v302 rfl
  have v309 : B.Cell (digits [4,9,5,8]) false 16384 := charged B (digits [4,9,5]) v308 rfl (by decide +kernel)
  have v310 : B.Cell (digits [8,10,4,9,5,8,11,9]) false 20800 := charged B (digits [8,10]) v309 rfl (by decide +kernel)
  have v311 : B.Cell (digits [4,8,26,9,5,8,11,9]) false 48744 := B.mul v307 v310 rfl
  have v312 : B.Cell (digits [10,4,27,5]) false 13976 := B.inv v305 rfl
  have v313 : B.Cell (digits [4,27,5,10]) false 17600 := charged B (digits [4,27,5]) v312 rfl (by decide +kernel)
  have v314 : B.Cell (digits [8,10,9,4,27,5,10,8,11,9]) false 22664 := charged B (digits [8,10,9])
        v313 rfl (by decide +kernel)
  have v315 : B.Cell (digits [4,8,26,9,27,5,10,8,11,9]) false 71408 := B.mul v311 v314 rfl
  have v316 : B.Cell (digits [8,10,9,11,4,26,8,27,9,5]) false 71408 := B.inv v315 rfl
  have v317 : B.Cell (digits [8,26,9,27]) false 11184 := by
    apply (good _ _).mpr
    change R 11184 ((X 4) * ((X 13) * ((X 4)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c6
  have v318 : B.Cell (digits [4,8,26,9,27,5]) false 12392 := charged B (digits [4]) v317 rfl (by decide +kernel)
  have v319 : B.Cell (digits [8,10,9,11]) false 83800 := B.mul v316 v318 rfl
  have v320 : B.Cell (digits [21,5,2,8,3,11,4,20]) false 14128 := charged B (digits [21,5]) v240 rfl (by decide +kernel)
  have v321 : B.Cell (digits [21,5,10,4,27,20]) false 13096 := charged B (digits [21]) v303 rfl (by decide +kernel)
  have v322 : B.Cell (digits [21,5,2,8,3,4,27,20]) false 27224 := B.mul v320 v321 rfl
  have v323 : B.Cell (digits [20,0,21,27]) false 3488 := by
    apply (good _ _).mpr
    change R 3488 ((X 10) * ((X 0) * ((X 10)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c2
  have v324 : B.Cell (digits [26,20,1,21]) false 3488 := B.inv v323 rfl
  have v325 : B.Cell (digits [21,26,20,1]) false 3816 := charged B (digits [21]) v324 rfl (by decide +kernel)
  have v326 : B.Cell (digits [21,5,2,8,3,4,20,1]) false 31040 := B.mul v322 v325 rfl
  have v327 : B.Cell (digits [0,21,5,2,0,3,4,20,7,1]) false 1511648 := charged B (digits [0]) v204 rfl (by decide +kernel)
  have v328 : B.Cell (digits [21,5,2,8,0,3,4,20,7,1]) false 1542688 := B.mul v326 v327 rfl
  have v329 : B.Cell (digits [0,21,5,2,9,3,4,20]) false 31040 := B.inv v326 rfl
  have v330 : B.Cell (digits [21,5,2,9,3,4,20,0]) false 36216 := charged B (digits [21,5,2,9,3,4,20])
        v329 rfl (by decide +kernel)
  have v331 : B.Cell (digits [0,6,21,5,2,9,3,4,20,0,7,1]) false 36872 := charged B (digits [0,6])
        v330 rfl (by decide +kernel)
  have v332 : B.Cell (digits [21,5,2,8,0,9,3,4,20,0,7,1]) false 1579560 := B.mul v328 v331 rfl
  have v333 : B.Cell (digits [6,21,5,2,1,3,4,20]) false 1511320 := B.inv v204 rfl
  have v334 : B.Cell (digits [21,5,2,1,3,4,20,6]) false 1516176 := charged B (digits
        [21,5,2,1,3,4,20]) v333 rfl (by decide +kernel)
  have v335 : B.Cell (digits [0,6,1,21,5,2,1,3,4,20,6,0,7,1]) false 1517160 := charged B (digits
        [0,6,1]) v334 rfl (by decide +kernel)
  have v336 : B.Cell (digits [21,5,2,8,0,9,1,3,4,20,6,0,7,1]) false 3096720 := B.mul v332 v335 rfl
  have v337 : B.Cell (digits [0,6,1,7,21,5,2,0,8,1,9,3,4,20]) false 3096720 := B.inv v336 rfl
  have v338 : B.Cell (digits [8,0,9,37]) false 4528 := by
    apply (good _ _).mpr
    change R 4528 ((X 4) * ((X 0) * ((X 4)⁻¹ * ((X 18)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c11
  have v339 : B.Cell (digits [0,22,37]) false 2760 := by
    apply (good _ _).mpr
    change R 2760 ((X 0) * ((X 11) * ((X 18)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c29
  have v340 : B.Cell (digits [36,23,1]) false 2760 := B.inv v339 rfl
  have v341 : B.Cell (digits [0,22,1,23]) false 3904 := by
    apply (good _ _).mpr
    change R 3904 ((X 0) * ((X 11) * ((X 0)⁻¹ * ((X 11)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c12
  have v342 : B.Cell (digits [36,1,23]) false 6664 := B.mul v340 v341 rfl
  have v343 : B.Cell (digits [8,0,9,1,23]) false 11192 := B.mul v338 v342 rfl
  have v344 : B.Cell (digits [21,5,2,8,0,9,1,23,3,4,20]) false 13456 := charged B (digits [21,5,2])
        v343 rfl (by decide +kernel)
  have v345 : B.Cell (digits [0,6,1,7,21,5,2,23,3,4,20]) false 3110176 := B.mul v337 v344 rfl
  have v346 : B.Cell (digits [21,5,2,22,3,4,20,0,21,5,2,9,23,3,4,20]) false 35896 := charged B
        (digits [21,5,2,22,3,4,20]) v329 rfl (by decide +kernel)
  have v347 : B.Cell (digits [0,6,1,7,0,21,5,2,9,23,3,4,20]) false 3146072 := B.mul v345 v346 rfl
  have v348 : B.Cell (digits [21,5,2,22,3,4,20,6,0,7,1]) false 3110176 := B.inv v345 rfl
  have v349 : B.Cell (digits [6,0,7,1,21,5,2,22,3,4,20]) false 3111488 := charged B (digits
        [6,0,7,1]) v348 rfl (by decide +kernel)
  have v350 : B.Cell (digits [21,5,2,22,8,3,4,20,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 3116992 :=
        charged B (digits [21,5,2,22,8,3,4,20]) v349 rfl (by decide +kernel)
  have v351 : B.Cell (digits [0,6,1,7,0,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 6263064 := B.mul
        v347 v350 rfl
  have v352 : B.Cell (digits [1,21,5,2,8,3,4,20]) false 31368 := charged B (digits [1]) v326 rfl (by decide +kernel)
  have v353 : B.Cell (digits [21,5,2,22,8,23,3,4,20,1,21,5,2,8,22,9,23,3,4,20]) false 37200 :=
        charged B (digits [21,5,2,22,8,23,3,4,20]) v352 rfl (by decide +kernel)
  have v354 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1,21,5,2,8,22,9,23,3,4,20]) false 6300264 :=
        B.mul v351 v353 rfl
  have v355 : B.Cell (digits [22,0,8,1,9]) false 11192 := B.inv v343 rfl
  have v356 : B.Cell (digits [0,8,1,9,22]) false 13144 := charged B (digits [0,8,1,9]) v355 rfl (by decide +kernel)
  have v357 : B.Cell (digits [22,8,0,8,1,9,22,9,23]) false 14120 := charged B (digits [22,8]) v356 rfl (by decide +kernel)
  have v358 : B.Cell (digits [8,0,9,1,8,0,8,1,9,22,9,23]) false 25312 := B.mul v343 v357 rfl
  have v359 : B.Cell (digits [22,8,23,8,0,9,1,9,0,8,1,9]) false 25312 := B.inv v358 rfl
  have v360 : B.Cell (digits [3,4,20,0,21,27,5,2]) false 5424 := charged B (digits [3,4]) v323 rfl (by decide +kernel)
  have v361 : B.Cell (digits [3,4,26,5,11,2]) false 14704 := charged B (digits [3,4]) v304 rfl (by decide +kernel)
  have v362 : B.Cell (digits [3,4,20,0,21,5,11,2]) false 20128 := B.mul v360 v361 rfl
  have v363 : B.Cell (digits [10,2,9,3]) false 12592 := B.inv v240 rfl
  have v364 : B.Cell (digits [3,10,2,9]) false 13320 := charged B (digits [3]) v363 rfl (by decide +kernel)
  have v365 : B.Cell (digits [3,4,20,0,21,5,2,9]) false 33448 := B.mul v362 v364 rfl
  have v366 : B.Cell (digits [8,3,4,20,1,21,5,2]) false 33448 := B.inv v365 rfl
  have v367 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,1,17,21,5,2]) false 38304 := charged B
        (digits [3,4,20,16,21,5,2]) v366 rfl (by decide +kernel)
  have v368 : B.Cell (digits [3,4,20,16,0,17,6,21,5,2]) false 173824 := charged B (digits [3,4,20])
        v113 rfl (by decide +kernel)
  have v369 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,6,21,5,2]) false 212128 := B.mul v367
        v368 rfl
  have v370 : B.Cell (digits [3,4,20,6,21,1,5,2]) false 7048 := charged B (digits [3,4]) v201 rfl (by decide +kernel)
  have v371 : B.Cell (digits [3,4,0,5,1,2]) false 1345152 := charged B (digits [3]) v196 rfl (by decide +kernel)
  have v372 : B.Cell (digits [3,4,20,6,21,5,1,2]) false 1352200 := B.mul v370 v371 rfl
  have v373 : B.Cell (digits [0,3,1,2]) false 159112 := charged B (digits [3]) v101 rfl (by decide +kernel)
  have v374 : B.Cell (digits [3,0,2,1]) false 159112 := B.inv v373 rfl
  have v375 : B.Cell (digits [3,4,20,6,21,5,2,1]) false 1511312 := B.mul v372 v374 rfl
  have v376 : B.Cell (digits [0,3,4,20,7,21,5,2]) false 1511312 := B.inv v375 rfl
  have v377 : B.Cell (digits [3,4,20,7,21,5,2,0]) false 1516168 := charged B (digits
        [3,4,20,7,21,5,2]) v376 rfl (by decide +kernel)
  have v378 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,0]) false 1728296 := B.mul v369
        v377 rfl
  have v379 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,7,17,21,5,2]) false 1516168 := charged B
        (digits [3,4,20,16,21,5,2]) v376 rfl (by decide +kernel)
  have v380 : B.Cell (digits [3,4,20,16,6,17,0,21,5,2]) false 7136 := charged B (digits [3,4,20])
        v108 rfl (by decide +kernel)
  have v381 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,0,21,5,2]) false 1523304 := B.mul v379
        v380 rfl
  have v382 : B.Cell (digits [3,4,20,1,21,5,2,8]) false 38304 := charged B (digits [3,4,20,1,21,5,2])
        v366 rfl (by decide +kernel)
  have v383 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,21,5,2,8]) false 1561608 := B.mul v381
        v382 rfl
  have v384 : B.Cell (digits [1,3,4,20,16,21,5,2,0,3,4,20,17,21,5,2,8,0]) false 1561936 := charged B
        (digits [1]) v383 rfl (by decide +kernel)
  have v385 : B.Cell (digits [3,4,20,16,21,5,2,8,0,3,4,20,17,21,5,2,8,0]) false 3290232 := B.mul
        v378 v384 rfl
  have v386 : B.Cell (digits [1,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) false 1728296 := B.inv v378 rfl
  have v387 : B.Cell (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,1]) false 1738656 := charged B
        (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) v386 rfl (by decide +kernel)
  have v388 : B.Cell (digits [1,9,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,1,8,0]) false 1739632 :=
        charged B (digits [1,9]) v387 rfl (by decide +kernel)
  have v389 : B.Cell (digits [3,4,20,16,21,5,2,8,0,9,3,4,20,17,21,5,2,1,8,0]) false 5029864 :=
        B.mul v385 v388 rfl
  have v390 : B.Cell (digits [9,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) false 1561608 := B.inv v383 rfl
  have v391 : B.Cell (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,9]) false 1571648 := charged B
        (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) v390 rfl (by decide +kernel)
  have v392 : B.Cell (digits [1,9,0,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,9,1,8,0]) false 1572952
        := charged B (digits [1,9,0]) v391 rfl (by decide +kernel)
  have v393 : B.Cell (digits [3,4,20,16,21,5,2,8,0,9,1,3,4,20,17,21,5,2,9,1,8,0]) false 6602816
        := B.mul v389 v392 rfl
  have v394 : B.Cell (digits [1,9,0,8,3,4,20,16,21,5,2,0,8,1,9,3,4,20,17,21,5,2]) false 6602816
        := B.inv v393 rfl
  have v395 : B.Cell (digits [3,4,20,16,21,5,2,0,8,1,9,3,4,20,17,21,5,2,1,9,0,8]) false 6614480
        := charged B (digits [3,4,20,16,21,5,2,0,8,1,9,3,4,20,17,21,5,2]) v394 rfl (by decide +kernel)
  have v396 : B.Cell (digits [1,9,0,3,4,20,16,21,5,2,0,8,1,9,3,4,20,17,21,5,2,1,9,0,8,1,8,0])
        false 6615784 := charged B (digits [1,9,0]) v395 rfl (by decide +kernel)
  have v397 : B.Cell (digits [3,4,20,16,21,5,2,8,0,9,0,8,1,9,3,4,20,17,21,5,2,1,9,0,8,1,8,0])
        false 11645648 := B.mul v389 v396 rfl
  have v398 : B.Cell (digits
        [1,9,0,9,1,8,0,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,9,1,9,0,8,1,8,0]) false 1574904 :=
        charged B (digits [1,9,0,9,1,8,0]) v391 rfl (by decide +kernel)
  have v399 : B.Cell (digits
        [3,4,20,16,21,5,2,8,0,9,0,8,1,9,1,3,4,20,17,21,5,2,9,1,9,0,8,1,8,0]) false 13220552 :=
        B.mul v397 v398 rfl
  have v400 : B.Cell (digits
        [1,9,0,9,1,8,0,8,3,4,20,16,21,5,2,0,8,0,9,1,8,1,9,3,4,20,17,21,5,2]) false 13220552 :=
        B.inv v399 rfl
  have v401 : B.Cell (digits [22,0,0,8,1,9,22,1,23]) false 13800 := charged B (digits [22,0]) v356 rfl (by decide +kernel)
  have v402 : B.Cell (digits [8,0,9,0,8,1,9,22,1,23]) false 24992 := B.mul v343 v401 rfl
  have v403 : B.Cell (digits [22,0,23,1]) false 3904 := B.inv v341 rfl
  have v404 : B.Cell (digits [8,0,9,0,8,1,9,1]) false 28896 := B.mul v402 v403 rfl
  have v405 : B.Cell (digits [3,4,20,16,21,5,2,8,0,9,0,8,1,9,1,3,4,20,17,21,5,2]) false 33752 :=
        charged B (digits [3,4,20,16,21,5,2]) v404 rfl (by decide +kernel)
  have v406 : B.Cell (digits [1,9,0,9,1,8,0,8]) false 13254304 := B.mul v400 v405 rfl
  have v407 : B.Cell (digits [9,1,9,0,8,1,8,0]) false 13254304 := B.inv v406 rfl
  have v408 : B.Cell (digits [0,8,1,8,0,9,1,9]) false 13255928 := charged B (digits [8,0,8]) v407 rfl (by decide +kernel)
  have v409 : B.Cell (digits [8,0,8,1,9,0,9,1]) false 13255928 := B.inv v408 rfl
  have v410 : B.Cell (digits [8,0,9,1,8,0,8,1,9,9]) false 13257880 := charged B (digits [8,0,9,1])
        v409 rfl (by decide +kernel)
  have v411 : B.Cell (digits [22,8,23,9]) false 13283192 := B.mul v359 v410 rfl
  have v412 : B.Cell (digits [21,5,2,22,8,23,9,3,4,20]) false 13285456 := charged B (digits [21,5,2])
        v411 rfl (by decide +kernel)
  have v413 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1]) false 19585720 := B.mul v354 v412 rfl
  have v414 : B.Cell (digits [0,0,6,1,7,1,6,0,7,1]) false 19585720 := B.inv v413 rfl
  have v415 : B.Cell (digits [6,0,7,0,6,1,7,1]) false 19587032 := charged B (digits [6,0,7,1]) v414 rfl (by decide +kernel)
  have v416 : B.Cell (digits [21,5,2,22,3,4,20,6,21,5,2,1,23,3,4,20]) false 1516176 := charged B
        (digits [21,5,2,22,3,4,20]) v333 rfl (by decide +kernel)
  have v417 : B.Cell (digits [0,6,1,21,5,2,1,23,3,4,20]) false 4626352 := B.mul v345 v416 rfl
  have v418 : B.Cell (digits [21,5,2,22,0,3,4,20,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 3116672 :=
        charged B (digits [21,5,2,22,0,3,4,20]) v349 rfl (by decide +kernel)
  have v419 : B.Cell (digits [0,6,1,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 7743024 := B.mul v417
        v418 rfl
  have v420 : B.Cell (digits [7,21,5,2,0,3,4,20]) false 1511648 := charged B (digits [7]) v204 rfl (by decide +kernel)
  have v421 : B.Cell (digits [21,5,2,22,0,23,3,4,20,7,21,5,2,0,22,1,23,3,4,20]) false 1517160 :=
        charged B (digits [21,5,2,22,0,23,3,4,20]) v420 rfl (by decide +kernel)
  have v422 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,22,1,23,3,4,20]) false 9260184 := B.mul
        v419 v421 rfl
  have v423 : B.Cell (digits [21,5,2,22,0,23,1,3,4,20]) false 6168 := charged B (digits [21,5,2])
        v403 rfl (by decide +kernel)
  have v424 : B.Cell (digits [0,6,1,6,0,7,1,7]) false 9266352 := B.mul v422 v423 rfl
  have v425 : B.Cell (digits [15,16,14,17,12,14]) false 2936 := charged B (digits [15]) v160 rfl (by decide +kernel)
  have v426 : B.Cell (digits [16,4,14,17,12,14]) false 6832 := B.mul v103 v425 rfl
  have v427 : B.Cell (digits [15,13,16,5,17,15,12,14]) false 6656 := charged B (digits [15,13]) v117 rfl (by decide +kernel)
  have v428 : B.Cell (digits [16,4,14,5,17,15,12,14]) false 13488 := B.mul v426 v427 rfl
  have v429 : B.Cell (digits [15,13,14,16,15,17,13,15,12,14]) false 4816 := charged B (digits
        [15,13,14]) v162 rfl (by decide +kernel)
  have v430 : B.Cell (digits [16,4,14,5,15,17,13,15,12,14]) false 18304 := B.mul v428 v429 rfl
  have v431 : B.Cell (digits [15,13,14,12]) false 13032 := charged B (digits [15,13]) v135 rfl (by decide +kernel)
  have v432 : B.Cell (digits [16,4,14,5,15,17]) false 31336 := B.mul v430 v431 rfl
  have v433 : B.Cell (digits [4,14,5,15]) false 31664 := charged B (digits [17]) v432 rfl (by decide +kernel)
  have v434 : B.Cell (digits [15,4,14,5]) false 31992 := charged B (digits [15]) v433 rfl (by decide +kernel)
  have v435 : B.Cell (digits [16,12,2,5,3,17]) false 16016 := charged B (digits [16]) v172 rfl (by decide +kernel)
  have v436 : B.Cell (digits [2,16,3,17]) false 5608 := B.inv v27 rfl
  have v437 : B.Cell (digits [3,17,2,16]) false 6664 := charged B (digits [3,17]) v436 rfl (by decide +kernel)
  have v438 : B.Cell (digits [2,16,4,3,17,2,16,5,17,3]) false 8928 := charged B (digits [2,16,4])
        v437 rfl (by decide +kernel)
  have v439 : B.Cell (digits [16,2,4,3,17,2,16,5,17,3]) false 14536 := B.mul v27 v438 rfl
  have v440 : B.Cell (digits [16,12,17,2,16,5,17,3]) false 30552 := B.mul v435 v439 rfl
  have v441 : B.Cell (digits [2,16,4,17,14,3]) false 4624 := charged B (digits [2]) v103 rfl (by decide +kernel)
  have v442 : B.Cell (digits [16,12,17,2,14,3]) false 35176 := B.mul v440 v441 rfl
  have v443 : B.Cell (digits [15,16,12,17,2,14,3,14]) false 35504 := charged B (digits [15]) v442 rfl (by decide +kernel)
  have v444 : B.Cell (digits [16,4,12,17,2,14,3,14]) false 39400 := B.mul v103 v443 rfl
  have v445 : B.Cell (digits [15,2,15,3,16,5,17,15,2,14,3,14]) false 7872 := charged B (digits
        [15,2,15,3]) v117 rfl (by decide +kernel)
  have v446 : B.Cell (digits [16,4,12,5,17,15,2,14,3,14]) false 47272 := B.mul v444 v445 rfl
  have v447 : B.Cell (digits [2,15,3,16,13,17]) false 35176 := B.inv v442 rfl
  have v448 : B.Cell (digits [16,13,17,2,15,3]) false 36400 := charged B (digits [16,13,17]) v447 rfl (by decide +kernel)
  have v449 : B.Cell (digits [15,2,15,3,14,16,13,17,2,15,3,15,2,14,3,14]) false 38840 := charged B
        (digits [15,2,15,3,14]) v448 rfl (by decide +kernel)
  have v450 : B.Cell (digits [16,4,12,5,13,17,2,15,3,15,2,14,3,14]) false 86112 := B.mul v446
        v449 rfl
  have v451 : B.Cell (digits [15,2,15,3,14,2,14,3,16,12,4,13,5,17]) false 86112 := B.inv v450 rfl
  have v452 : B.Cell (digits [16,4,12,5,13,15,17]) false 24120 := charged B (digits [16]) v138 rfl (by decide +kernel)
  have v453 : B.Cell (digits [15,2,15,3,14,2,14,3,16,15,17]) false 110232 := B.mul v451 v452 rfl
  have v454 : B.Cell (digits [15,2,15,3,14,2,14,3,12]) false 112840 := B.mul v453 v160 rfl
  have v455 : B.Cell (digits [2,15,3,14,2,14,3,12,15]) false 113168 := charged B (digits [14]) v454 rfl (by decide +kernel)
  have v456 : B.Cell (digits [14,2,14,3,12,15,2,15,3]) false 114952 := charged B (digits [2,14,3])
        v455 rfl (by decide +kernel)
  have v457 : B.Cell (digits [13,16,12,17,2,14,3,12]) false 35744 := charged B (digits [13]) v442 rfl (by decide +kernel)
  have v458 : B.Cell (digits [16,14,12,17,2,14,3,12]) false 38352 := B.mul v160 v457 rfl
  have v459 : B.Cell (digits [13,2,15,3,16,15,17,13,2,14,3,12]) false 5944 := charged B (digits
        [13,2,15,3]) v162 rfl (by decide +kernel)
  have v460 : B.Cell (digits [16,14,12,15,17,13,2,14,3,12]) false 44296 := B.mul v458 v459 rfl
  have v461 : B.Cell (digits [13,2,15,3,12,16,13,17,2,15,3,13,2,14,3,12]) false 39320 := charged B
        (digits [13,2,15,3,12]) v448 rfl (by decide +kernel)
  have v462 : B.Cell (digits [16,14,12,15,13,17,2,15,3,13,2,14,3,12]) false 83616 := B.mul v460
        v461 rfl
  have v463 : B.Cell (digits [13,2,15,3,12,2,14,3,16,12,14,13,15,17]) false 83616 := B.inv v462 rfl
  have v464 : B.Cell (digits [16,14,12,15,13,17]) false 12464 := charged B (digits [16]) v135 rfl (by decide +kernel)
  have v465 : B.Cell (digits [13,2,15,3,12,2,14,3]) false 96080 := B.mul v463 v464 rfl
  have v466 : B.Cell (digits [2,15,3,13,2,14,3,12]) false 96080 := B.inv v465 rfl
  have v467 : B.Cell (digits [2,14,3,12,2,15,3,13]) false 98432 := charged B (digits [2,14,3,12])
        v466 rfl (by decide +kernel)
  have v468 : B.Cell (digits [12,2,14,3,13,2,15,3]) false 98432 := B.inv v467 rfl
  have v469 : B.Cell (digits [2,14,3,13,2,15,3,12]) false 102568 := charged B (digits
        [2,14,3,13,2,15,3]) v468 rfl (by decide +kernel)
  have v470 : B.Cell (digits [2,14,3,14,13,2,15,3,12,2,14,3,15,2,15,3]) false 106464 := charged B
        (digits [2,14,3,14,2,15,3]) v469 rfl (by decide +kernel)
  have v471 : B.Cell (digits [14,12,2,14,3,15,2,15,3]) false 221416 := B.mul v456 v470 rfl
  have v472 : B.Cell (digits [2,14,3,14,2,15,3,13,15]) false 221416 := B.inv v471 rfl
  have v473 : B.Cell (digits [2,14,3,14,2,15,3,39]) false 236520 := B.mul v472 v136 rfl
  have v474 : B.Cell (digits [12,14,13,15]) false 12136 := B.inv v135 rfl
  have v475 : B.Cell (digits [5,8,4,9]) false 14528 := charged B (digits [5]) v308 rfl (by decide +kernel)
  have v476 : B.Cell (digits [38,4,13,5]) false 8688 := B.inv v124 rfl
  have v477 : B.Cell (digits [5,38,4,13]) false 9896 := charged B (digits [5]) v476 rfl (by decide +kernel)
  have v478 : B.Cell (digits [8,5,38,4,13,9]) false 10544 := charged B (digits [8]) v477 rfl (by decide +kernel)
  have v479 : B.Cell (digits [5,8,38,4,13,9]) false 25072 := B.mul v475 v478 rfl
  have v480 : B.Cell (digits [8,5,9,4]) false 14528 := B.inv v475 rfl
  have v481 : B.Cell (digits [5,9,4,8]) false 17592 := charged B (digits [5,9,4]) v480 rfl (by decide +kernel)
  have v482 : B.Cell (digits [8,12,5,9,4,8,13,9]) false 18808 := charged B (digits [8,12]) v481 rfl (by decide +kernel)
  have v483 : B.Cell (digits [5,8,38,9,4,8,13,9]) false 43880 := B.mul v479 v482 rfl
  have v484 : B.Cell (digits [12,5,39,4]) false 9896 := B.inv v477 rfl
  have v485 : B.Cell (digits [5,39,4,12]) false 12640 := charged B (digits [5,39,4]) v484 rfl (by decide +kernel)
  have v486 : B.Cell (digits [8,12,9,5,39,4,12,8,13,9]) false 14504 := charged B (digits [8,12,9])
        v485 rfl (by decide +kernel)
  have v487 : B.Cell (digits [5,8,38,9,39,4,12,8,13,9]) false 58384 := B.mul v483 v486 rfl
  have v488 : B.Cell (digits [8,12,9,13,5,38,8,39,9,4]) false 58384 := B.inv v487 rfl
  have v489 : B.Cell (digits [38,8,39,9]) false 5104 := by
    apply (good _ _).mpr
    change R 5104 ((X 19) * ((X 4) * ((X 19)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c23
  have v490 : B.Cell (digits [8,38,9,39]) false 5104 := B.inv v489 rfl
  have v491 : B.Cell (digits [5,8,38,9,39,4]) false 6312 := charged B (digits [5]) v490 rfl (by decide +kernel)
  have v492 : B.Cell (digits [8,12,9,13]) false 64696 := B.mul v488 v491 rfl
  have v493 : B.Cell (digits [12,8,13,9]) false 64696 := B.inv v492 rfl
  have v494 : B.Cell (digits [8,18,9,19]) false 7240 := B.inv v222 rfl
  have v495 : B.Cell (digits [19,8,18,9]) false 7568 := charged B (digits [19]) v494 rfl (by decide +kernel)
  have v496 : B.Cell (digits [18,21,5,2,19,8,18,9,3,4,20,19]) false 10160 := charged B (digits
        [18,21,5,2]) v495 rfl (by decide +kernel)
  have v497 : B.Cell (digits [18,21,5,2,8,3,4,20,1,19]) false 31368 := charged B (digits [18]) v326 rfl (by decide +kernel)
  have v498 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,1,19]) false 41528 := B.mul v496 v497 rfl
  have v499 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,19,1]) false 1778096 := B.mul v498 v93 rfl
  have v500 : B.Cell (digits [0,18,21,5,2,19,0,18,3,4,20,19,7,1]) false 3255128 := charged B (digits
        [0]) v208 rfl (by decide +kernel)
  have v501 : B.Cell (digits [18,21,5,2,19,8,0,18,3,4,20,19,7,1]) false 5033224 := B.mul v499
        v500 rfl
  have v502 : B.Cell (digits [0,18,21,5,2,19,9,18,3,4,20,19]) false 1778096 := B.inv v499 rfl
  have v503 : B.Cell (digits [18,21,5,2,19,9,18,3,4,20,19,0]) false 1784584 := charged B (digits
        [18,21,5,2,19,9,18,3,4,20,19]) v502 rfl (by decide +kernel)
  have v504 : B.Cell (digits [0,6,18,21,5,2,19,9,18,3,4,20,19,0,7,1]) false 1785240 := charged B
        (digits [0,6]) v503 rfl (by decide +kernel)
  have v505 : B.Cell (digits [18,21,5,2,19,8,0,9,18,3,4,20,19,0,7,1]) false 6818464 := B.mul v501
        v504 rfl
  have v506 : B.Cell (digits [6,18,21,5,2,19,1,18,3,4,20,19]) false 3254800 := B.inv v208 rfl
  have v507 : B.Cell (digits [18,21,5,2,19,1,18,3,4,20,19,6]) false 3260968 := charged B (digits
        [18,21,5,2,19,1,18,3,4,20,19]) v506 rfl (by decide +kernel)
  have v508 : B.Cell (digits [0,6,1,18,21,5,2,19,1,18,3,4,20,19,6,0,7,1]) false 3261952 := charged B
        (digits [0,6,1]) v507 rfl (by decide +kernel)
  have v509 : B.Cell (digits [18,21,5,2,19,8,0,9,1,18,3,4,20,19,6,0,7,1]) false 10080416 := B.mul
        v505 v508 rfl
  have v510 : B.Cell (digits [0,6,1,7,18,21,5,2,19,0,8,1,9,18,3,4,20,19]) false 10080416 := B.inv
        v509 rfl
  have v511 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,0,8,1,9]) false 10083336 := charged B
        (digits [18,3,4,20,19]) v510 rfl (by decide +kernel)
  have v512 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 10094528 := B.mul v511
        v343 rfl
  have v513 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,0,8,1,9]) false 3098984 := charged B (digits
        [3,4,20]) v337 rfl (by decide +kernel)
  have v514 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 3110176 := B.mul v513 v343 rfl
  have v515 : B.Cell (digits [6,4,26,5,11,7]) false 14304 := charged B (digits [6]) v305 rfl (by decide +kernel)
  have v516 : B.Cell (digits [4,6,26,5,11,7]) false 41544 := B.mul v153 v515 rfl
  have v517 : B.Cell (digits [4,7,5,6]) false 29984 := charged B (digits [4,7,5]) v154 rfl (by decide +kernel)
  have v518 : B.Cell (digits [6,10,4,7,5,6,11,7]) false 34080 := charged B (digits [6,10]) v517 rfl (by decide +kernel)
  have v519 : B.Cell (digits [4,6,26,7,5,6,11,7]) false 75624 := B.mul v516 v518 rfl
  have v520 : B.Cell (digits [6,10,7,4,27,5,10,6,11,7]) false 22024 := charged B (digits [6,10,7])
        v313 rfl (by decide +kernel)
  have v521 : B.Cell (digits [4,6,26,7,27,5,10,6,11,7]) false 97648 := B.mul v519 v520 rfl
  have v522 : B.Cell (digits [6,10,7,11,4,26,6,27,7,5]) false 97648 := B.inv v521 rfl
  have v523 : B.Cell (digits [6,20,0,21,27,7]) false 3816 := charged B (digits [6]) v323 rfl (by decide +kernel)
  have v524 : B.Cell (digits [20,8,0,21,27,7]) false 7304 := B.mul v216 v523 rfl
  have v525 : B.Cell (digits [20,9,21,6]) false 4792 := charged B (digits [20,9,21]) v217 rfl (by decide +kernel)
  have v526 : B.Cell (digits [6,26,20,9,21,6,27,7]) false 6328 := charged B (digits [6,26]) v525 rfl (by decide +kernel)
  have v527 : B.Cell (digits [20,8,0,9,21,6,27,7]) false 13632 := B.mul v524 v526 rfl
  have v528 : B.Cell (digits [20,1,21,26]) false 4472 := charged B (digits [20,1,21]) v324 rfl (by decide +kernel)
  have v529 : B.Cell (digits [6,26,7,20,1,21,26,6,27,7]) false 6336 := charged B (digits [6,26,7])
        v528 rfl (by decide +kernel)
  have v530 : B.Cell (digits [20,8,0,9,1,21,26,6,27,7]) false 19968 := B.mul v527 v529 rfl
  have v531 : B.Cell (digits [6,26,7,27,20,0,8,1,9,21]) false 19968 := B.inv v530 rfl
  have v532 : B.Cell (digits [20,8,0,9,1,23,21]) false 11520 := charged B (digits [20]) v343 rfl (by decide +kernel)
  have v533 : B.Cell (digits [6,26,7,27,20,23,21]) false 31488 := B.mul v531 v532 rfl
  have v534 : B.Cell (digits [20,22,21,25]) false 5096 := by
    apply (good _ _).mpr
    change R 5096 ((X 10) * ((X 11) * ((X 10)⁻¹ * ((X 12)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c15
  have v535 : B.Cell (digits [6,26,7,27,25]) false 36584 := B.mul v533 v534 rfl
  have v536 : B.Cell (digits [4,6,26,7,27,25,5]) false 37792 := charged B (digits [4]) v535 rfl (by decide +kernel)
  have v537 : B.Cell (digits [6,10,7,11,4,25,5]) false 135440 := B.mul v522 v536 rfl
  have v538 : B.Cell (digits [4,22,0,8,1,9,5]) false 12400 := charged B (digits [4]) v355 rfl (by decide +kernel)
  have v539 : B.Cell (digits [8,4,0,5,1,9]) false 1345072 := charged B (digits [8]) v196 rfl (by decide +kernel)
  have v540 : B.Cell (digits [4,8,0,5,1,9]) false 1358392 := B.mul v302 v539 rfl
  have v541 : B.Cell (digits [8,0,4,9,5,8,1,9]) false 17360 := charged B (digits [8,0]) v309 rfl (by decide +kernel)
  have v542 : B.Cell (digits [4,8,0,9,5,8,1,9]) false 1375752 := B.mul v540 v541 rfl
  have v543 : B.Cell (digits [4,1,5,0]) false 1347168 := charged B (digits [4,1,5]) v197 rfl (by decide +kernel)
  have v544 : B.Cell (digits [8,0,9,4,1,5,0,8,1,9]) false 1348792 := charged B (digits [8,0,9]) v543 rfl (by decide +kernel)
  have v545 : B.Cell (digits [4,8,0,9,1,5,0,8,1,9]) false 2724544 := B.mul v542 v544 rfl
  have v546 : B.Cell (digits [4,22,5,0,8,1,9]) false 2736944 := B.mul v538 v545 rfl
  have v547 : B.Cell (digits [4,22,5,23]) false 2748136 := B.mul v546 v343 rfl
  have v548 : B.Cell (digits [22,4,23,5]) false 2748136 := B.inv v547 rfl
  have v549 : B.Cell (digits [23,4,22,5]) false 2748464 := charged B (digits [23]) v547 rfl (by decide +kernel)
  have v550 : B.Cell (digits [4,22,24,5,23,4,22,25,23,5]) false 2752816 := charged B (digits
        [4,22,24,5]) v549 rfl (by decide +kernel)
  have v551 : B.Cell (digits [22,4,24,5,23,4,22,25,23,5]) false 5500952 := B.mul v548 v550 rfl
  have v552 : B.Cell (digits [22,24,23,29]) false 7928 := by
    apply (good _ _).mpr
    change R 7928 ((X 11) * ((X 12) * ((X 11)⁻¹ * ((X 14)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c24
  have v553 : B.Cell (digits [28,25,11]) false 9384 := by
    apply (good _ _).mpr
    change R 9384 ((X 14) * ((X 12)⁻¹ * ((X 5)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c25
  have v554 : B.Cell (digits [22,24,23,25,11]) false 17312 := B.mul v552 v553 rfl
  have v555 : B.Cell (digits [4,22,24,23,25,11,5]) false 18520 := charged B (digits [4]) v554 rfl (by decide +kernel)
  have v556 : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 5519472 := B.mul v551 v555 rfl
  have v557 : B.Cell (digits [5,11,4,26]) false 18952 := charged B (digits [5,11,4]) v304 rfl (by decide +kernel)
  have v558 : B.Cell (digits [26,18,5,11,4,26,19,27]) false 20488 := charged B (digits [26,18]) v557 rfl (by decide +kernel)
  have v559 : B.Cell (digits [5,10,4,18,5,11,4,26,19,27]) false 33256 := B.mul v303 v558 rfl
  have v560 : B.Cell (digits [26,18,27,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false 36328 :=
        charged B (digits [26,18,27,19]) v559 rfl (by decide +kernel)
  have v561 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false
        69584 := B.mul v559 v560 rfl
  have v562 : B.Cell (digits [26,18,27,31]) false 13184 := by
    apply (good _ _).mpr
    change R 13184 ((X 13) * ((X 9) * ((X 13)⁻¹ * ((X 15)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c27
  have v563 : B.Cell (digits [30,19,26,18,27,31,18,31]) false 17520 := charged B (digits [30,19]) v562 rfl (by decide +kernel)
  have v564 : B.Cell (digits [26,18,27,19,26,18,27,31,18,31]) false 30704 := B.mul v562 v563 rfl
  have v565 : B.Cell (digits [30,19,30,19]) true 26304 := by
    apply (odd _ _).mpr
    change R 26304 ((X 15) * ((X 9)⁻¹ * ((X 15) * ((X 9)⁻¹ * (1))))) j
    simpa only [mul_assoc, mul_one] using h.c28
  have v566 : B.Cell (digits [26,18,27,19,26,18,27,19]) true 57008 := B.mul v564 v565 rfl
  have v567 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,19]) true 126592 := B.mul v561
        v566 rfl
  have v568 : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 127800 := charged B
        (digits [4]) v567 rfl (by decide +kernel)
  have v569 : B.Cell (digits [4,18,5,10,4,19,5,11,4,18,5,10,4,19,5,11]) true 127800 := B.inv v568 rfl
  have v570 : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 138080 := charged B
        (digits [10,4,19,5,11]) v569 rfl (by decide +kernel)
  have v571 : B.Cell (digits [15,4,12,5,13]) false 24120 := charged B (digits [15]) v138 rfl (by decide +kernel)
  have v572 : B.Cell (digits [18,3,4,20,3,4,20,0,19,1,18,21,5,2,21,5,2,19]) false 1741752 :=
        charged B (digits [18,3,4,20,3,4,20,19]) v93 rfl (by decide +kernel)
  have v573 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,19,9]) false 1781016 := charged B (digits
        [18,3,4,20,19]) v502 rfl (by decide +kernel)
  have v574 : B.Cell (digits [8,18,21,5,2,19,7,18,3,4,20,19]) false 233016 := B.inv v223 rfl
  have v575 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,21,5,2,19,7,18,3,4,20,19]) false 2014032
        := B.mul v573 v574 rfl
  have v576 : B.Cell (digits [18,3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,19,7]) false 2016952 :=
        charged B (digits [18,3,4,20,19]) v575 rfl (by decide +kernel)
  have v577 : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 3758704 := B.mul v572
        v576 rfl
  have v578 : B.Cell (digits [3,4,20,3,4,20,19,0,18,1,21,5,2,21,5,2]) false 1741424 := charged B
        (digits [3,4,20,3,4,20]) v95 rfl (by decide +kernel)
  have v579 : B.Cell (digits [8,21,5,2,7,3,4,20]) false 218864 := B.inv v219 rfl
  have v580 : B.Cell (digits [3,4,20,0,21,5,2,21,5,2,7,3,4,20]) false 252312 := B.mul v365 v579 rfl
  have v581 : B.Cell (digits [3,4,20,3,4,20,0,21,5,2,21,5,2,7]) false 254576 := charged B (digits
        [3,4,20]) v580 rfl (by decide +kernel)
  have v582 : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 1996000 := B.mul v578
        v581 rfl
  have v583 : B.Cell (digits [18,3,4,20,3,4,20,6,19,7,18,21,5,2,21,5,2,19]) false 8848 := charged B
        (digits [18,3,4,20,3,4,20,19]) v207 rfl (by decide +kernel)
  have v584 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,19,1]) false 3257720 := charged B (digits
        [18,3,4,20,19]) v506 rfl (by decide +kernel)
  have v585 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,21,5,2,19,9,18,3,4,20,19]) false 5035816
        := B.mul v584 v502 rfl
  have v586 : B.Cell (digits [18,3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,19,9]) false 5038736 :=
        charged B (digits [18,3,4,20,19]) v585 rfl (by decide +kernel)
  have v587 : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 5047584 := B.mul v583
        v586 rfl
  have v588 : B.Cell (digits [3,4,20,3,4,20,19,6,18,7,21,5,2,21,5,2]) false 8520 := charged B (digits
        [3,4,20,3,4,20]) v210 rfl (by decide +kernel)
  have v589 : B.Cell (digits [3,4,20,6,21,5,2,21,5,2,9,3,4,20]) false 1542352 := B.mul v375 v329 rfl
  have v590 : B.Cell (digits [3,4,20,3,4,20,6,21,5,2,21,5,2,9]) false 1544616 := charged B (digits
        [3,4,20]) v589 rfl (by decide +kernel)
  have v591 : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 1553136 := B.mul v588
        v590 rfl
  have v592 : B.Cell (digits [0,18,6,19,7,1]) false 3992 := charged B (digits [0]) v207 rfl (by decide +kernel)
  have v593 : B.Cell (digits [18,0,6,19,7,1]) false 1740560 := B.mul v93 v592 rfl
  have v594 : B.Cell (digits [0,6,18,1,19,0,7,1]) false 1738208 := charged B (digits [0,6]) v225 rfl (by decide +kernel)
  have v595 : B.Cell (digits [18,0,6,1,19,0,7,1]) false 3478768 := B.mul v593 v594 rfl
  have v596 : B.Cell (digits [18,7,19,6]) false 4648 := charged B (digits [18,7,19]) v209 rfl (by decide +kernel)
  have v597 : B.Cell (digits [0,6,1,18,7,19,6,0,7,1]) false 5632 := charged B (digits [0,6,1]) v596 rfl (by decide +kernel)
  have v598 : B.Cell (digits [18,0,6,1,7,19,6,0,7,1]) false 3484400 := B.mul v595 v597 rfl
  have v599 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,19,6,0,7,1,18,3,4,20,3,4,20,19]) false
        3489584 := charged B (digits [18,21,5,2,21,5,2,19]) v598 rfl (by decide +kernel)
  have v600 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,19,7,18,3,4,20,19]) false 3257720
        := charged B (digits [18,21,5,2,19]) v208 rfl (by decide +kernel)
  have v601 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,3,4,20,19,9]) false 3490736 :=
        B.mul v600 v223 rfl
  have v602 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,19,9,18,3,4,20,19]) false 235936 :=
        charged B (digits [18,21,5,2,19]) v223 rfl (by decide +kernel)
  have v603 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1]) false 2014032 :=
        B.mul v602 v499 rfl
  have v604 : B.Cell (digits [8,18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1,9]) false 2014680 :=
        charged B (digits [8]) v603 rfl (by decide +kernel)
  have v605 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,18,3,4,20,3,4,20,19,1,9]) false 5505416 :=
        B.mul v601 v604 rfl
  have v606 : B.Cell (digits [8,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) false 3490736 :=
        B.inv v601 rfl
  have v607 : B.Cell (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8]) false 3501432 :=
        charged B (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) v606 rfl (by decide +kernel)
  have v608 : B.Cell (digits [8,0,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8,1,9]) false 3502408
        := charged B (digits [8,0]) v607 rfl (by decide +kernel)
  have v609 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,18,3,4,20,3,4,20,19,8,1,9]) false 9007824
        := B.mul v605 v608 rfl
  have v610 : B.Cell (digits [0,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) false 2014032 :=
        B.inv v603 rfl
  have v611 : B.Cell (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0]) false 2024728 :=
        charged B (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) v610 rfl (by decide +kernel)
  have v612 : B.Cell (digits [8,0,9,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        2026352 := charged B (digits [8,0,9]) v611 rfl (by decide +kernel)
  have v613 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        11034176 := B.mul v609 v612 rfl
  have v614 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,0,8,1,9]) false 14523760
        := B.mul v599 v613 rfl
  have v615 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 14534952 :=
        B.mul v614 v343 rfl
  have v616 : B.Cell (digits [0,19,6,18,7,1]) false 4320 := charged B (digits [0]) v210 rfl (by decide +kernel)
  have v617 : B.Cell (digits [19,0,6,18,7,1]) false 1741216 := B.mul v95 v616 rfl
  have v618 : B.Cell (digits [0,19,1,18]) false 1736896 := B.inv v95 rfl
  have v619 : B.Cell (digits [19,1,18,0]) false 1737880 := charged B (digits [19,1,18]) v618 rfl (by decide +kernel)
  have v620 : B.Cell (digits [0,6,19,1,18,0,7,1]) false 1738536 := charged B (digits [0,6]) v619 rfl (by decide +kernel)
  have v621 : B.Cell (digits [19,0,6,1,18,0,7,1]) false 3479752 := B.mul v617 v620 rfl
  have v622 : B.Cell (digits [6,19,7,18]) false 3992 := B.inv v210 rfl
  have v623 : B.Cell (digits [19,7,18,6]) false 4976 := charged B (digits [19,7,18]) v622 rfl (by decide +kernel)
  have v624 : B.Cell (digits [0,6,1,19,7,18,6,0,7,1]) false 5960 := charged B (digits [0,6,1]) v623 rfl (by decide +kernel)
  have v625 : B.Cell (digits [19,0,6,1,7,18,6,0,7,1]) false 3485712 := B.mul v621 v624 rfl
  have v626 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,6,0,7,1,3,4,20,3,4,20]) false 3490240
        := charged B (digits [21,5,2,21,5,2]) v625 rfl (by decide +kernel)
  have v627 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,7,3,4,20]) false 1513584 := charged B (digits
        [21,5,2]) v204 rfl (by decide +kernel)
  have v628 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,3,4,20,9]) false 1732448 := B.mul v627 v219 rfl
  have v629 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,9,3,4,20]) false 221128 := charged B (digits
        [21,5,2]) v219 rfl (by decide +kernel)
  have v630 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,3,4,20,1]) false 252168 := B.mul v629 v326 rfl
  have v631 : B.Cell (digits [8,21,5,2,21,5,2,6,3,4,20,3,4,20,1,9]) false 252816 := charged B (digits
        [8]) v630 rfl (by decide +kernel)
  have v632 : B.Cell (digits [21,5,2,21,5,2,0,6,3,4,20,3,4,20,1,9]) false 1985264 := B.mul v628
        v631 rfl
  have v633 : B.Cell (digits [8,21,5,2,21,5,2,1,3,4,20,3,4,20]) false 1732448 := B.inv v628 rfl
  have v634 : B.Cell (digits [21,5,2,21,5,2,1,3,4,20,3,4,20,8]) false 1741832 := charged B (digits
        [21,5,2,21,5,2,1,3,4,20,3,4,20]) v633 rfl (by decide +kernel)
  have v635 : B.Cell (digits [8,0,21,5,2,21,5,2,1,3,4,20,3,4,20,8,1,9]) false 1742808 := charged B
        (digits [8,0]) v634 rfl (by decide +kernel)
  have v636 : B.Cell (digits [21,5,2,21,5,2,0,6,1,3,4,20,3,4,20,8,1,9]) false 3728072 := B.mul
        v632 v635 rfl
  have v637 : B.Cell (digits [0,21,5,2,21,5,2,7,3,4,20,3,4,20]) false 252168 := B.inv v630 rfl
  have v638 : B.Cell (digits [21,5,2,21,5,2,7,3,4,20,3,4,20,0]) false 261552 := charged B (digits
        [21,5,2,21,5,2,7,3,4,20,3,4,20]) v637 rfl (by decide +kernel)
  have v639 : B.Cell (digits [8,0,9,21,5,2,21,5,2,7,3,4,20,3,4,20,0,8,1,9]) false 263176 := charged B
        (digits [8,0,9]) v638 rfl (by decide +kernel)
  have v640 : B.Cell (digits [21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,0,8,1,9]) false 3991248 :=
        B.mul v636 v639 rfl
  have v641 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,0,8,1,9]) false 7481488
        := B.mul v626 v640 rfl
  have v642 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 7492680 :=
        B.mul v641 v343 rfl
  refine ⟨?_, ?_⟩
  · constructor
    · have b : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 25920000 :=
        B.rest v208 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))))))))))) 1 at v
      change R 25920000 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X 10)⁻¹ *
          (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,0,3,4,20,7]) false 25920000 :=
        B.rest v204 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 25920000 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 3))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          3))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 25920000 :=
        B.rest v223 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))))))))))) 1 at v
      change R 25920000 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X 10)⁻¹ *
          (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,6,3,4,20,9]) false 25920000 :=
        B.rest v219 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          4)⁻¹ * (1))))))))) 1 at v
      change R 25920000 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 4))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          4))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          4)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X
          2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ *
          (X 1))⁻¹ * ((X 9))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ *
          (X 1) * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) *
          (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 25920000 :=
        B.rest v237 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 25920000 (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹) * ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹)⁻¹) 1
      have hw : (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) *
          ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹) =
          ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 25920000 :=
        B.rest v239 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 25920000 (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹)⁻¹) 1
      have hw : (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)
          * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹)
          = ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,8,3,11]) false 25920000 :=
        B.rest v240 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,8,3,11]) false 25920000 :=
        B.rest v240 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 25920000 :=
        B.rest v163 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 25920000 :=
        B.rest v163 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 25920000 :=
        B.rest v300 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
          0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          (1))))))))))))))))))))))) 1 at v
      change R 25920000 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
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
    · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 25920000 :=
        B.rest v300 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
          0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          (1))))))))))))))))))))))) 1 at v
      change R 25920000 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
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
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
      have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
      have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 25920000 :=
        B.rest v301 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
          at v
      change R 25920000 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
      have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
          * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 25920000 :=
        B.rest v301 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
          at v
      change R 25920000 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
      have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
          * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,2,2]) false 25920000 :=
        B.rest v31 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 25920000 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 25920000 :=
        B.rest v31 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 25920000 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,6,3,7]) false 25920000 :=
        B.rest v169 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,6,3,7]) false 25920000 :=
        B.rest v169 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [8,10,9,11]) false 25920000 :=
        B.rest v319 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [8,10,9,11]) false 25920000 :=
        B.rest v319 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 25920000 :=
        B.rest v415 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          0)⁻¹ * (1))))))))) 1 at v
      change R 25920000 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
          * ((X 0)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 25920000 :=
        B.rest v415 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          0)⁻¹ * (1))))))))) 1 at v
      change R 25920000 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
          * ((X 0)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 25920000 :=
        B.rest v424 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 25920000 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
          (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
          0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 25920000 :=
        B.rest v424 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 25920000 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
          (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
          0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,14,5]) false 25920000 :=
        B.rest v434 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [15,4,14,5]) false 25920000 :=
        B.rest v434 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 25920000 :=
        B.rest v473 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 25920000 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 25920000 :=
        B.rest v473 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 25920000 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,13,15]) false 25920000 :=
        B.rest v474 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,13,15]) false 25920000 :=
        B.rest v474 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,0,5,1]) false 25920000 :=
        B.rest v196 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,0,5,1]) false 25920000 :=
        B.rest v196 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,6,5,7]) false 25920000 :=
        B.rest v153 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,6,5,7]) false 25920000 :=
        B.rest v153 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,8,5,9]) false 25920000 :=
        B.rest v302 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,8,5,9]) false 25920000 :=
        B.rest v302 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 25920000 :=
        B.rest v493 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 25920000 :=
        B.rest v493 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 25920000 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 10260000 :=
        B.rest v512 rfl (by decide)
      have v := (good _ _).mp b
      change R 10260000 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X
          0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ *
          (1)))))))))))))))) 1 at v
      change R 10260000 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X
          0)⁻¹ * (X 3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) = ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 3240000 :=
        B.rest v514 rfl (by decide)
      have v := (good _ _).mp b
      change R 3240000 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) 1 at v
      change R 3240000 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X
          10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 10)⁻¹
          * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) = ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X
          0)⁻¹ * ((X 3)⁻¹ * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
      have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
      have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 25920000 :=
        B.rest v537 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
          (1)))))))) 1 at v
      change R 25920000 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
          ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 25920000 :=
        B.rest v537 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
          (1)))))))) 1 at v
      change R 25920000 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
          ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹) 1
      have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹) 1
      have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 25920000 :=
        B.rest v556 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ *
          ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
      change R 25920000 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
          ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
          2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 25920000 :=
        B.rest v556 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ *
          ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
      change R 25920000 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
          ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
          2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) *
          (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
      have hw : (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) * (X
          2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X
          9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
      have hw : (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9)⁻¹ *
          (X 2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 25920000 :=
        B.rest v568 rfl (by decide)
      have v := (odd _ _).mp b
      change R 25920000 ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X
          2)⁻¹ * ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ *
          (1))))))))))))))))) j at v
      change R 25920000 (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)
          * ((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) j
      have hw : (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X
          5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = ((X 5) *
          ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5) * ((X 2)
          * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * (1))))))))))))))))) :=
          by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 25920000 :=
        B.rest v570 rfl (by decide)
      have v := (odd _ _).mp b
      change R 25920000 ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X
          2)⁻¹ * ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ *
          (1))))))))))))))))) j at v
      change R 25920000 (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹)
          * ((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) j
      have hw : (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X
          5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = ((X 5) *
          ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5) * ((X 2)
          * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * (1))))))))))))))))) :=
          by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 25920000 :=
        B.rest v571 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 25920000 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 25920000 :=
        B.rest v571 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 25920000 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,39]) false 25920000 :=
        B.rest v126 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 25920000 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,39]) false 25920000 :=
        B.rest v126 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 25920000 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
          2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X
          2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ *
          (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X
          1))⁻¹ * ((X 9))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 25920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 (1) 1 at v
      change R 25920000 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) *
          ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1)
          * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9)
          * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X
          9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 25920000 :=
        B.rest v577 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0)
          * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 25920000 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹
          * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
          ((X 3))⁻¹) 1
      have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          3))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 25920000 :=
        B.rest v582 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
          0) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹
          * (1))))))))))))))))) 1 at v
      change R 25920000 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
    · have b : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 25920000 :=
        B.rest v587 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3)
          * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 25920000 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹
          * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
          ((X 4))⁻¹) 1
      have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          4))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 25920000 :=
        B.rest v591 rfl (by decide)
      have v := (good _ _).mp b
      change R 25920000 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
          3) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 4)⁻¹
          * (1))))))))))))))))) 1 at v
      change R 25920000 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
    · have b : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 49140000 :=
        B.rest v615 rfl (by decide)
      have v := (good _ _).mp b
      change R 49140000 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2)
          * ((X 10) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
      change R 49140000 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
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
    · have b : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 42660000 :=
        B.rest v642 rfl (by decide)
      have v := (good _ _).mp b
      change R 42660000 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ *
          ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹
          * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
      change R 42660000 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
          ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 11))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X 0)
          * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ *
          (X 2)⁻¹ * (X 1))⁻¹ * ((X 11))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹
          * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X
          2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
  · constructor
    · have b : B.Cell (digits [2,4,3,13]) false 1920000 :=
        B.rest v163 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 1920000 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 1920000 :=
        B.rest v163 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 1920000 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 1920000 :=
        B.rest v31 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 1920000 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 1920000 :=
        B.rest v31 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 1920000 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 1920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 (1) 1 at v
      change R 1920000 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 (1) 1 at v
      change R 1920000 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 (1) 1 at v
      change R 1920000 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 (1) 1 at v
      change R 1920000 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,14,5]) false 1920000 :=
        B.rest v434 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 1920000 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [15,4,14,5]) false 1920000 :=
        B.rest v434 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 1920000 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 1920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 (1) 1 at v
      change R 1920000 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 (1) 1 at v
      change R 1920000 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 1920000 :=
        B.rest v473 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 1920000 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 1920000 :=
        B.rest v473 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 1920000 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,8,13,9]) false 1920000 :=
        B.rest v493 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 1920000 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 1920000 :=
        B.rest v493 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 1920000 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 1920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 (1) 1 at v
      change R 1920000 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1920000 :=
        B.rest v224 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 (1) 1 at v
      change R 1920000 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 1920000 :=
        B.rest v571 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 1920000 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 1920000 :=
        B.rest v571 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 1920000 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,39]) false 1920000 :=
        B.rest v126 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 1920000 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,39]) false 1920000 :=
        B.rest v126 rfl (by decide)
      have v := (good _ _).mp b
      change R 1920000 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 1920000 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v

theorem bounds {d k : ℕ} {η : ℝ} {Z : Rect d k}
    {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Moves Z η (FareTwine.fee i) (X i) (Y i)) (he : 0 ≤ η)
    (h : FareTwine.Inputs (Bound Z η) X (-1)) :
    Profile.Large (Bound Z (((540000:ℕ):ℝ)*η)) (restore X) (-1) ∧
    Chord.Pair (Bound Z (((40000:ℕ):ℝ)*η) 48) (restore X) (-1) := by
  obtain ⟨b,c⟩ := derive X (weightedBook m he) (-1) (Bound Z η) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) h
  rw [Fare.rescale] at b
  refine ⟨b,?_⟩
  rw [← Fare.rescale]
  exact c

#print axioms bounds
end
end MIPStar.Connes.Phase3Wing.Flags
