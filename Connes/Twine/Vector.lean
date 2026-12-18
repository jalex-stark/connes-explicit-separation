module

public import Connes.Twine.Program

@[expose] public section
/-! The finite vector.
Generated from the chosen signed cycles by generate.py. -/
namespace MIPStar.Connes.Twine

open Square Crest
open Fuse (Ledger Sign digits exactBook metricBook)

noncomputable section

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem recover {G : Type} [Group G] (X : Fin 20 → G) (B : Ledger X) (j : G)
    (R : ℕ → G → G → Prop) (good : ∀ r p, B.defect false r p ↔ R r p 1)
    (odd : ∀ r p, B.defect true r p ↔ R r p j) (h : Rows (R 48) X j) :
    Arch.Seed (R 157226) (restore X) j := by
  have v0 : B.Cell (digits [34,32,34,3]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 17) * ((X 16) * ((X 17) * ((X 1)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c9
  have v1 : B.Cell (digits [2,35,33,35]) false 48 := B.inv v0 rfl
  have v2 : B.Cell (digits [1,1,1,35]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 17)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c8
  have v3 : B.Cell (digits [34,0,0,0]) false 48 := B.inv v2 rfl
  have v4 : B.Cell (digits [32,32,32,0]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 16) * ((X 16) * ((X 16) * ((X 0) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c7
  have v5 : B.Cell (digits [1,33,33,33]) false 48 := B.inv v4 rfl
  have v6 : B.Cell (digits [32,32,32,1,33,33,33,33,33,33]) false 54 := B.act (digits
        [32,32,32]) v5 rfl
  have v7 : B.Cell (digits [1,1,33,33,33,33,33,33]) false 102 := B.mul v5 v6 rfl
  have v8 : B.Cell (digits [32,32,32,32,32,32,1,33,33,33,33,33,33,33,33,33]) false 60 := B.act
        (digits [32,32,32,32,32,32]) v5 rfl
  have v9 : B.Cell (digits [1,1,1,33,33,33,33,33,33,33,33,33]) false 162 := B.mul v7 v8 rfl
  have v10 : B.Cell (digits [34,33,33,33,33,33,33,33,33,33]) false 210 := B.mul v3 v9 rfl
  have v11 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,34,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 230 := B.act (digits [32,32,32,32,32,32,32,32,32,32])
        v10 rfl
  have v12 : B.Cell (digits
        [34,32,34,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 440 := B.mul
        v10 v11 rfl
  have v13 : B.Cell (digits [2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false
        488 := B.mul v1 v12 rfl
  have v14 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3]) false
        488 := B.inv v13 rfl
  have v15 : B.Cell (digits [3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false
        490 := B.act (digits [3]) v14 rfl
  have v16 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,2,32])
        false 528 := B.act (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) v13 rfl
  have v17 : B.Cell (digits [3,33,2,32]) false 1018 := B.mul v15 v16 rfl
  have v18 : B.Cell (digits [33,3,32,2]) false 1018 := B.inv v17 rfl
  have v19 : B.Cell (digits [3,33,3,32,2,2]) false 1020 := B.act (digits [3]) v18 rfl
  have v20 : B.Cell (digits [33,33,3,32,2,32]) false 1020 := B.act (digits [33]) v18 rfl
  have v21 : B.Cell (digits [33,33,3,32,32,2]) false 2038 := B.mul v20 v18 rfl
  have v22 : B.Cell (digits [3,3,33,33,3,32,32,2,2,2]) false 2042 := B.act (digits [3,3]) v21 rfl
  have v23 : B.Cell (digits [3,33,3,33,3,32,32,2,2,2]) false 3062 := B.mul v19 v22 rfl
  have v24 : B.Cell (digits [16,16,3]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 8) * ((X 8) * ((X 1)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c18
  have v25 : B.Cell (digits [2,17,17]) false 48 := B.inv v24 rfl
  have v26 : B.Cell (digits [16,2,17,17,17]) false 50 := B.act (digits [16]) v25 rfl
  have v27 : B.Cell (digits [16,2,17,3]) false 98 := B.mul v26 v24 rfl
  have v28 : B.Cell (digits [16,16,2,17,3,17]) false 100 := B.act (digits [16]) v27 rfl
  have v29 : B.Cell (digits [2,2,17,3,17]) false 148 := B.mul v25 v28 rfl
  have v30 : B.Cell (digits [16,2,16,2]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 8) * ((X 1) * ((X 8) * ((X 1) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c10
  have v31 : B.Cell (digits [2,2,2]) false 196 := B.mul v29 v30 rfl
  have v32 : B.Cell (digits [3,3,3]) false 196 := B.inv v31 rfl
  have v33 : B.Cell (digits [3,33,3,33,3,32,32]) false 3258 := B.mul v23 v32 rfl
  have v34 : B.Cell (digits [0,32,32,32]) false 50 := B.act (digits [0]) v4 rfl
  have v35 : B.Cell (digits [33,33,33,1]) false 50 := B.inv v34 rfl
  have v36 : B.Cell (digits [3,33,3,33,3,33,1]) false 3308 := B.mul v33 v35 rfl
  have v37 : B.Cell (digits [0,32,2,32,2,32,2]) false 3308 := B.inv v36 rfl
  have v38 : B.Cell (digits [18,0,32,2,32,2,32,2,19]) false 3310 := B.act (digits [18]) v37 rfl
  have v39 : B.Cell (digits [1,3,33,3,33,3,33]) false 3310 := B.act (digits [1]) v36 rfl
  have v40 : B.Cell (digits [18,3,33,3,33,3,33,19,1,3,33,3,33,3,33,18,32,2,32,2,32,2,19]) false
        3326 := B.act (digits [18,3,33,3,33,3,33,19]) v39 rfl
  have v41 : B.Cell (digits [18,0,19,1,3,33,3,33,3,33,18,32,2,32,2,32,2,19]) false 6636 :=
        B.mul v38 v40 rfl
  have v42 : B.Cell (digits [18,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19])
        false 490 := B.act (digits [18]) v13 rfl
  have v43 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,3,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 532 := B.act (digits
        [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19]) v15 rfl
  have v44 : B.Cell (digits [18,2,19,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 1022 := B.mul v42 v43 rfl
  have v45 : B.Cell (digits [18,32,19,33]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 9) * ((X 16) * ((X 9)⁻¹ * ((X 16)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c3
  have v46 : B.Cell (digits [32,18,32,19,33,33]) false 50 := B.act (digits [32]) v45 rfl
  have v47 : B.Cell (digits [18,32,32,19,33,33]) false 98 := B.mul v45 v46 rfl
  have v48 : B.Cell (digits [32,32,18,32,19,33,33,33]) false 52 := B.act (digits [32,32]) v45 rfl
  have v49 : B.Cell (digits [18,32,32,32,19,33,33,33]) false 150 := B.mul v47 v48 rfl
  have v50 : B.Cell (digits [32,32,32,18,32,19,33,33,33,33]) false 54 := B.act (digits
        [32,32,32]) v45 rfl
  have v51 : B.Cell (digits [18,32,32,32,32,19,33,33,33,33]) false 204 := B.mul v49 v50 rfl
  have v52 : B.Cell (digits [32,32,32,32,18,32,19,33,33,33,33,33]) false 56 := B.act (digits
        [32,32,32,32]) v45 rfl
  have v53 : B.Cell (digits [18,32,32,32,32,32,19,33,33,33,33,33]) false 260 := B.mul v51 v52 rfl
  have v54 : B.Cell (digits [32,32,32,32,32,18,32,19,33,33,33,33,33,33]) false 58 := B.act
        (digits [32,32,32,32,32]) v45 rfl
  have v55 : B.Cell (digits [18,32,32,32,32,32,32,19,33,33,33,33,33,33]) false 318 := B.mul v53
        v54 rfl
  have v56 : B.Cell (digits [32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33]) false 60 :=
        B.act (digits [32,32,32,32,32,32]) v45 rfl
  have v57 : B.Cell (digits [18,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33]) false 378 :=
        B.mul v55 v56 rfl
  have v58 : B.Cell (digits [32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33]) false 62
        := B.act (digits [32,32,32,32,32,32,32]) v45 rfl
  have v59 : B.Cell (digits [18,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33]) false 440
        := B.mul v57 v58 rfl
  have v60 : B.Cell (digits [32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33])
        false 64 := B.act (digits [32,32,32,32,32,32,32,32]) v45 rfl
  have v61 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33])
        false 504 := B.mul v59 v60 rfl
  have v62 : B.Cell (digits
        [32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,33]) false 66 := B.act
        (digits [32,32,32,32,32,32,32,32,32]) v45 rfl
  have v63 : B.Cell (digits
        [18,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,33]) false 570 := B.mul
        v61 v62 rfl
  have v64 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 68 := B.act (digits [32,32,32,32,32,32,32,32,32,32]) v45 rfl
  have v65 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 638 := B.mul v63 v64 rfl
  have v66 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 70 := B.act (digits [32,32,32,32,32,32,32,32,32,32,32]) v45 rfl
  have v67 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 708 := B.mul v65 v66 rfl
  have v68 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 72 := B.act (digits [32,32,32,32,32,32,32,32,32,32,32,32])
        v45 rfl
  have v69 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 780 := B.mul v67 v68 rfl
  have v70 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 74 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl
  have v71 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 854 := B.mul v69 v70 rfl
  have v72 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 76 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl
  have v73 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 930 := B.mul v71 v72 rfl
  have v74 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 78 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl
  have v75 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 1008 := B.mul v73 v74 rfl
  have v76 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 80 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl
  have v77 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 1088 := B.mul v75 v76 rfl
  have v78 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 82 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl
  have v79 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 1170 := B.mul v77 v78 rfl
  have v80 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 84 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v45 rfl
  have v81 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 1254 := B.mul v79 v80 rfl
  have v82 : B.Cell (digits [18,2,19,3]) false 2276 := B.mul v44 v81 rfl
  have v83 : B.Cell (digits [2,18,3,19]) false 2276 := B.inv v82 rfl
  have v84 : B.Cell (digits [18,3,19,2]) false 2282 := B.act (digits [18,3,19]) v83 rfl
  have v85 : B.Cell (digits [32,18,33,19]) false 48 := B.inv v45 rfl
  have v86 : B.Cell (digits [18,33,19,32]) false 54 := B.act (digits [18,33,19]) v85 rfl
  have v87 : B.Cell (digits [3,18,33,19,32,2]) false 56 := B.act (digits [3]) v86 rfl
  have v88 : B.Cell (digits [18,3,33,19,32,2]) false 2338 := B.mul v84 v87 rfl
  have v89 : B.Cell (digits [3,33,18,3,33,19,32,2,32,2]) false 2342 := B.act (digits [3,33])
        v88 rfl
  have v90 : B.Cell (digits [18,3,33,3,33,19,32,2,32,2]) false 4680 := B.mul v88 v89 rfl
  have v91 : B.Cell (digits [3,33,3,33,18,3,33,19,32,2,32,2,32,2]) false 2346 := B.act (digits
        [3,33,3,33]) v88 rfl
  have v92 : B.Cell (digits [18,3,33,3,33,3,33,19,32,2,32,2,32,2]) false 7026 := B.mul v90 v91 rfl
  have v93 : B.Cell (digits [18,0,19,1]) false 13662 := B.mul v41 v92 rfl
  have v94 : B.Cell (digits [0,18,1,19]) false 13662 := B.inv v93 rfl
  have v95 : B.Cell (digits [19,0,18,1]) false 13664 := B.act (digits [19]) v94 rfl
  have v96 : B.Cell (digits [18,21,5,2,19,0,18,1,3,4,20,19]) false 13672 := B.act (digits
        [18,21,5,2]) v95 rfl
  have v97 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 88 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v34 rfl
  have v98 : B.Cell (digits [2,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 576 :=
        B.mul v13 v97 rfl
  have v99 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3,32,32,32]) false
        522 := B.act (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v15 rfl
  have v100 : B.Cell (digits [2,0,3,32,32,32]) false 1098 := B.mul v98 v99 rfl
  have v101 : B.Cell (digits [2,0,3,1]) false 1148 := B.mul v100 v35 rfl
  have v102 : B.Cell (digits [21,5,2,0,3,1,4,20]) false 1152 := B.act (digits [21,5]) v101 rfl
  have v103 : B.Cell (digits [16,4,17,14]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 8) * ((X 2) * ((X 8)⁻¹ * ((X 7) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c20
  have v104 : B.Cell (digits [17,17,2]) false 52 := B.act (digits [17,17]) v25 rfl
  have v105 : B.Cell (digits [2,0,17,17,2,1,3]) false 56 := B.act (digits [2,0]) v104 rfl
  have v106 : B.Cell (digits [16,16,0,17,17,2,1,3]) false 104 := B.mul v24 v105 rfl
  have v107 : B.Cell (digits [16,16,0,17,17,1]) false 1252 := B.mul v106 v101 rfl
  have v108 : B.Cell (digits [16,6,17,0]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 8) * ((X 3) * ((X 8)⁻¹ * ((X 0) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c5
  have v109 : B.Cell (digits [1,16,7,17]) false 48 := B.inv v108 rfl
  have v110 : B.Cell (digits [16,7,17,1]) false 54 := B.act (digits [16,7,17]) v109 rfl
  have v111 : B.Cell (digits [0,16,6,17]) false 54 := B.inv v110 rfl
  have v112 : B.Cell (digits [16,16,0,17,6,17]) false 1306 := B.mul v107 v111 rfl
  have v113 : B.Cell (digits [16,0,17,6]) false 1308 := B.act (digits [17]) v112 rfl
  have v114 : B.Cell (digits [15,16,0,17,6,14]) false 1310 := B.act (digits [15]) v113 rfl
  have v115 : B.Cell (digits [16,4,0,17,6,14]) false 1358 := B.mul v103 v114 rfl
  have v116 : B.Cell (digits [15,16,5,17]) false 48 := B.inv v103 rfl
  have v117 : B.Cell (digits [16,5,17,15]) false 54 := B.act (digits [16,5,17]) v116 rfl
  have v118 : B.Cell (digits [15,7,16,5,17,15,6,14]) false 58 := B.act (digits [15,7]) v117 rfl
  have v119 : B.Cell (digits [16,4,0,5,17,15,6,14]) false 1416 := B.mul v115 v118 rfl
  have v120 : B.Cell (digits [7,16,1,17]) false 1308 := B.inv v113 rfl
  have v121 : B.Cell (digits [16,1,17,7]) false 1314 := B.act (digits [16,1,17]) v120 rfl
  have v122 : B.Cell (digits [15,7,14,16,1,17,7,15,6,14]) false 1320 := B.act (digits
        [15,7,14]) v121 rfl
  have v123 : B.Cell (digits [16,4,0,5,1,17,7,15,6,14]) false 2736 := B.mul v119 v122 rfl
  have v124 : B.Cell (digits [4,12,5,39]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 19)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c19
  have v125 : B.Cell (digits [14,39,12]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 7) * ((X 19)⁻¹ * ((X 6) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c30
  have v126 : B.Cell (digits [12,14,39]) false 50 := B.act (digits [12]) v125 rfl
  have v127 : B.Cell (digits [14,12,14,39,15]) false 52 := B.act (digits [14]) v126 rfl
  have v128 : B.Cell (digits [38,15,13]) false 50 := B.inv v126 rfl
  have v129 : B.Cell (digits [15,13,38]) false 54 := B.act (digits [15,13]) v128 rfl
  have v130 : B.Cell (digits [14,38,15,15,13,38,14,39,15]) false 60 := B.act (digits
        [14,38,15]) v129 rfl
  have v131 : B.Cell (digits [14,12,15,13,38,14,39,15]) false 112 := B.mul v127 v130 rfl
  have v132 : B.Cell (digits [14,39,15,38]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 7) * ((X 19)⁻¹ * ((X 7)⁻¹ * ((X 19) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c21
  have v133 : B.Cell (digits [39,14,38,15]) false 48 := B.inv v132 rfl
  have v134 : B.Cell (digits [14,38,15,39]) false 50 := B.act (digits [38]) v133 rfl
  have v135 : B.Cell (digits [14,12,15,13]) false 162 := B.mul v131 v134 rfl
  have v136 : B.Cell (digits [14,12,39]) false 212 := B.mul v135 v126 rfl
  have v137 : B.Cell (digits [38,13,15]) false 212 := B.inv v136 rfl
  have v138 : B.Cell (digits [4,12,5,13,15]) false 260 := B.mul v124 v137 rfl
  have v139 : B.Cell (digits [14,12,4,13,5]) false 260 := B.inv v138 rfl
  have v140 : B.Cell (digits [12,4,13,5,14]) false 268 := B.act (digits [12,4,13,5]) v139 rfl
  have v141 : B.Cell (digits [14,6,12,4,13,5,14,7,15]) false 272 := B.act (digits [14,6]) v140 rfl
  have v142 : B.Cell (digits [4,12,5,13,6,12,4,13,5,14,7,15]) false 532 := B.mul v138 v141 rfl
  have v143 : B.Cell (digits [14,6,15,4,12,5,13,7,12,4,13,5]) false 532 := B.inv v142 rfl
  have v144 : B.Cell (digits [15,16,6,17,0,14]) false 50 := B.act (digits [15]) v108 rfl
  have v145 : B.Cell (digits [16,4,6,17,0,14]) false 98 := B.mul v103 v144 rfl
  have v146 : B.Cell (digits [15,1,16,5,17,15,0,14]) false 58 := B.act (digits [15,1]) v117 rfl
  have v147 : B.Cell (digits [16,4,6,5,17,15,0,14]) false 156 := B.mul v145 v146 rfl
  have v148 : B.Cell (digits [15,1,14,16,7,17,1,15,0,14]) false 60 := B.act (digits [15,1,14])
        v110 rfl
  have v149 : B.Cell (digits [16,4,6,5,7,17,1,15,0,14]) false 216 := B.mul v147 v148 rfl
  have v150 : B.Cell (digits [14,0,15,1]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 7) * ((X 0) * ((X 7)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c17
  have v151 : B.Cell (digits [15,1,14,0]) false 52 := B.act (digits [1,15]) v150 rfl
  have v152 : B.Cell (digits [16,4,6,5,7,17]) false 268 := B.mul v149 v151 rfl
  have v153 : B.Cell (digits [4,6,5,7]) false 270 := B.act (digits [17]) v152 rfl
  have v154 : B.Cell (digits [6,4,7,5]) false 270 := B.inv v153 rfl
  have v155 : B.Cell (digits [2,4,17,17,2,5,3]) false 56 := B.act (digits [2,4]) v104 rfl
  have v156 : B.Cell (digits [16,16,4,17,17,2,5,3]) false 104 := B.mul v24 v155 rfl
  have v157 : B.Cell (digits [2,4,3,16,16,5,17,17]) false 104 := B.inv v156 rfl
  have v158 : B.Cell (digits [16,16,4,17,14,17]) false 50 := B.act (digits [16]) v103 rfl
  have v159 : B.Cell (digits [2,4,3,16,14,17]) false 154 := B.mul v157 v158 rfl
  have v160 : B.Cell (digits [16,14,17,12]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 8) * ((X 7) * ((X 8)⁻¹ * ((X 6) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c16
  have v161 : B.Cell (digits [13,16,15,17]) false 48 := B.inv v160 rfl
  have v162 : B.Cell (digits [16,15,17,13]) false 54 := B.act (digits [16,15,17]) v161 rfl
  have v163 : B.Cell (digits [2,4,3,13]) false 208 := B.mul v159 v162 rfl
  have v164 : B.Cell (digits [2,6,17,17,2,7,3]) false 56 := B.act (digits [2,6]) v104 rfl
  have v165 : B.Cell (digits [16,16,6,17,17,2,7,3]) false 104 := B.mul v24 v164 rfl
  have v166 : B.Cell (digits [2,6,3,16,16,7,17,17]) false 104 := B.inv v165 rfl
  have v167 : B.Cell (digits [16,16,6,17,0,17]) false 50 := B.act (digits [16]) v108 rfl
  have v168 : B.Cell (digits [2,6,3,16,0,17]) false 154 := B.mul v166 v167 rfl
  have v169 : B.Cell (digits [2,6,3,7]) false 1468 := B.mul v168 v121 rfl
  have v170 : B.Cell (digits [12,2,6,3,7,13]) false 1470 := B.act (digits [12]) v169 rfl
  have v171 : B.Cell (digits [2,4,6,3,7,13]) false 1678 := B.mul v163 v170 rfl
  have v172 : B.Cell (digits [12,2,5,3]) false 208 := B.inv v163 rfl
  have v173 : B.Cell (digits [2,5,3,12]) false 214 := B.act (digits [2,5,3]) v172 rfl
  have v174 : B.Cell (digits [12,6,2,5,3,12,7,13]) false 218 := B.act (digits [12,6]) v173 rfl
  have v175 : B.Cell (digits [2,4,6,5,3,12,7,13]) false 1896 := B.mul v171 v174 rfl
  have v176 : B.Cell (digits [6,2,7,3]) false 1468 := B.inv v169 rfl
  have v177 : B.Cell (digits [2,7,3,6]) false 1474 := B.act (digits [2,7,3]) v176 rfl
  have v178 : B.Cell (digits [12,6,13,2,7,3,6,12,7,13]) false 1480 := B.act (digits [12,6,13])
        v177 rfl
  have v179 : B.Cell (digits [2,4,6,5,7,3,6,12,7,13]) false 3376 := B.mul v175 v178 rfl
  have v180 : B.Cell (digits [12,6,13,7,2,6,4,7,5,3]) false 3376 := B.inv v179 rfl
  have v181 : B.Cell (digits [2,4,6,5,7,3]) false 272 := B.act (digits [2]) v153 rfl
  have v182 : B.Cell (digits [12,6,13,7]) false 3648 := B.mul v180 v181 rfl
  have v183 : B.Cell (digits [6,12,7,13]) false 3648 := B.inv v182 rfl
  have v184 : B.Cell (digits [4,6,12,7,13,5]) false 3650 := B.act (digits [4]) v183 rfl
  have v185 : B.Cell (digits [6,4,12,7,13,5]) false 3920 := B.mul v154 v184 rfl
  have v186 : B.Cell (digits [6,5,7,4]) false 276 := B.act (digits [6,5,7]) v153 rfl
  have v187 : B.Cell (digits [4,12,6,5,7,4,13,5]) false 280 := B.act (digits [4,12]) v186 rfl
  have v188 : B.Cell (digits [6,4,12,5,7,4,13,5]) false 4200 := B.mul v185 v187 rfl
  have v189 : B.Cell (digits [6,13,7,12]) false 3654 := B.act (digits [6,13,7]) v182 rfl
  have v190 : B.Cell (digits [4,12,5,6,13,7,12,4,13,5]) false 3660 := B.act (digits [4,12,5])
        v189 rfl
  have v191 : B.Cell (digits [6,4,12,5,13,7,12,4,13,5]) false 7860 := B.mul v188 v190 rfl
  have v192 : B.Cell (digits [4,12,5,13,6,12,4,13,5,7]) false 7860 := B.inv v191 rfl
  have v193 : B.Cell (digits [14,6,15,7]) false 8392 := B.mul v143 v192 rfl
  have v194 : B.Cell (digits [15,7,14,6]) false 8396 := B.act (digits [7,15]) v193 rfl
  have v195 : B.Cell (digits [16,4,0,5,1,17]) false 11132 := B.mul v123 v194 rfl
  have v196 : B.Cell (digits [4,0,5,1]) false 11134 := B.act (digits [17]) v195 rfl
  have v197 : B.Cell (digits [0,4,1,5]) false 11134 := B.inv v196 rfl
  have v198 : B.Cell (digits [5,0,4,1]) false 11136 := B.act (digits [5]) v197 rfl
  have v199 : B.Cell (digits [21,5,0,4,1,20]) false 11138 := B.act (digits [21]) v198 rfl
  have v200 : B.Cell (digits [21,5,2,0,3,4,1,20]) false 12290 := B.mul v102 v199 rfl
  have v201 : B.Cell (digits [20,6,21,1]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 10) * ((X 3) * ((X 10)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c0
  have v202 : B.Cell (digits [0,20,7,21]) false 48 := B.inv v201 rfl
  have v203 : B.Cell (digits [21,0,20,7]) false 50 := B.act (digits [21]) v202 rfl
  have v204 : B.Cell (digits [21,5,2,0,3,4,20,7]) false 12340 := B.mul v200 v203 rfl
  have v205 : B.Cell (digits [18,21,5,2,0,3,4,20,7,19]) false 12342 := B.act (digits [18]) v204 rfl
  have v206 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,7,19]) false 26014 := B.mul v96 v205 rfl
  have v207 : B.Cell (digits [18,6,19,7]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 9) * ((X 3) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c13
  have v208 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 26062 := B.mul v206 v207 rfl
  have v209 : B.Cell (digits [6,18,7,19]) false 48 := B.inv v207 rfl
  have v210 : B.Cell (digits [19,6,18,7]) false 50 := B.act (digits [19]) v209 rfl
  have v211 : B.Cell (digits [18,21,5,2,19,6,18,7,3,4,20,19]) false 58 := B.act (digits
        [18,21,5,2]) v210 rfl
  have v212 : B.Cell (digits [21,5,2,6,3,7,4,20]) false 1472 := B.act (digits [21,5]) v169 rfl
  have v213 : B.Cell (digits [5,6,4,7]) false 272 := B.act (digits [5]) v154 rfl
  have v214 : B.Cell (digits [21,5,6,4,7,20]) false 274 := B.act (digits [21]) v213 rfl
  have v215 : B.Cell (digits [21,5,2,6,3,4,7,20]) false 1746 := B.mul v212 v214 rfl
  have v216 : B.Cell (digits [20,8,21,7]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 10) * ((X 4) * ((X 10)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c1
  have v217 : B.Cell (digits [6,20,9,21]) false 48 := B.inv v216 rfl
  have v218 : B.Cell (digits [21,6,20,9]) false 50 := B.act (digits [21]) v217 rfl
  have v219 : B.Cell (digits [21,5,2,6,3,4,20,9]) false 1796 := B.mul v215 v218 rfl
  have v220 : B.Cell (digits [18,21,5,2,6,3,4,20,9,19]) false 1798 := B.act (digits [18]) v219 rfl
  have v221 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,9,19]) false 1856 := B.mul v211 v220 rfl
  have v222 : B.Cell (digits [18,8,19,9]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 9) * ((X 4) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c14
  have v223 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 1904 := B.mul v221 v222 rfl
  have v224 : B.Cell (digits []) false 0 := B.refl rfl
  have v225 : B.Cell (digits [18,1,19,0]) false 13668 := B.act (digits [18,1,19]) v94 rfl
  have v226 : B.Cell (digits [2,18,1,19,0,3]) false 13670 := B.act (digits [2]) v225 rfl
  have v227 : B.Cell (digits [18,2,1,19,0,3]) false 15946 := B.mul v82 v226 rfl
  have v228 : B.Cell (digits [2,1,18,1,19,0,0,3]) false 13672 := B.act (digits [2,1]) v225 rfl
  have v229 : B.Cell (digits [18,2,1,1,19,0,0,3]) false 29618 := B.mul v227 v228 rfl
  have v230 : B.Cell (digits [2,1,1,18,1,19,0,0,0,3]) false 13674 := B.act (digits [2,1,1])
        v225 rfl
  have v231 : B.Cell (digits [18,2,1,1,1,19,0,0,0,3]) false 43292 := B.mul v229 v230 rfl
  have v232 : B.Cell (digits [2,1,1,1,18,1,19,0,0,0,0,3]) false 13676 := B.act (digits
        [2,1,1,1]) v225 rfl
  have v233 : B.Cell (digits [18,2,1,1,1,1,19,0,0,0,0,3]) false 56968 := B.mul v231 v232 rfl
  have v234 : B.Cell (digits [2,1,1,1,1,18,1,19,0,0,0,0,0,3]) false 13678 := B.act (digits
        [2,1,1,1,1]) v225 rfl
  have v235 : B.Cell (digits [18,2,1,1,1,1,1,19,0,0,0,0,0,3]) false 70646 := B.mul v233 v234 rfl
  have v236 : B.Cell (digits [2,1,1,1,1,1,18,1,19,0,0,0,0,0,0,3]) false 13680 := B.act (digits
        [2,1,1,1,1,1]) v225 rfl
  have v237 : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 84326 := B.mul v235
        v236 rfl
  have v238 : B.Cell (digits [2,1,1,1,1,1,1,18,0,0,0,0,0,0,3,19]) false 84326 := B.inv v237 rfl
  have v239 : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 84328 := B.act (digits
        [19]) v238 rfl
  have v240 : B.Cell (digits [2,8,3,11]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c4
  have v241 : B.Cell (digits [0,2,1,3]) false 1148 := B.inv v101 rfl
  have v242 : B.Cell (digits [2,1,3,0]) false 1154 := B.act (digits [2,1,3]) v241 rfl
  have v243 : B.Cell (digits [1,2,1,3,0,0]) false 1156 := B.act (digits [1]) v242 rfl
  have v244 : B.Cell (digits [2,1,1,3,0,0]) false 2310 := B.mul v242 v243 rfl
  have v245 : B.Cell (digits [1,1,2,1,3,0,0,0]) false 1158 := B.act (digits [1,1]) v242 rfl
  have v246 : B.Cell (digits [2,1,1,1,3,0,0,0]) false 3468 := B.mul v244 v245 rfl
  have v247 : B.Cell (digits [1,1,1,2,1,3,0,0,0,0]) false 1160 := B.act (digits [1,1,1]) v242 rfl
  have v248 : B.Cell (digits [2,1,1,1,1,3,0,0,0,0]) false 4628 := B.mul v246 v247 rfl
  have v249 : B.Cell (digits [1,1,1,1,2,1,3,0,0,0,0,0]) false 1162 := B.act (digits [1,1,1,1])
        v242 rfl
  have v250 : B.Cell (digits [2,1,1,1,1,1,3,0,0,0,0,0]) false 5790 := B.mul v248 v249 rfl
  have v251 : B.Cell (digits [1,1,1,1,1,2,1,3,0,0,0,0,0,0]) false 1164 := B.act (digits
        [1,1,1,1,1]) v242 rfl
  have v252 : B.Cell (digits [2,1,1,1,1,1,1,3,0,0,0,0,0,0]) false 6954 := B.mul v250 v251 rfl
  have v253 : B.Cell (digits [1,1,1,1,1,1,2,0,0,0,0,0,0,3]) false 6954 := B.inv v252 rfl
  have v254 : B.Cell (digits [2,1,1,1,1,1,1,2,0,0,0,0,0,0,3,3]) false 6956 := B.act (digits
        [2]) v253 rfl
  have v255 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,3,0,0,0,0,0,0]) false 6966
        := B.act (digits [1,1,1,1,1,1]) v253 rfl
  have v256 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3]) false 13920
        := B.mul v255 v253 rfl
  have v257 : B.Cell (digits [2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 13924 := B.act (digits [2,2]) v256 rfl
  have v258 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 20880 := B.mul v254 v257 rfl
  have v259 : B.Cell (digits [3,33,3,33,3,33,0,32,2,32,2,32,2,32,2,32,2,32,2]) false 3320 :=
        B.act (digits [3,33,3,33,3,33]) v37 rfl
  have v260 : B.Cell (digits [0,0,32,2,32,2,32,2,32,2,32,2,32,2]) false 6628 := B.mul v37 v259 rfl
  have v261 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,0,0,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2]) false 6652 := B.act (digits
        [3,33,3,33,3,33,3,33,3,33,3,33]) v260 rfl
  have v262 : B.Cell (digits [0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2]) false 13280 := B.mul v260 v261 rfl
  have v263 : B.Cell (digits [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,0,0,0,
         0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2]) false 13328 := B.act (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33]) v262 rfl
  have v264 : B.Cell (digits [0,0,0,0,0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2]) false 26608 := B.mul v262 v263 rfl
  have v265 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,0,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2]) false 3404 := B.act (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33]) v37 rfl
  have v266 : B.Cell (digits [0,0,0,0,0,0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2]) false 30012 := B.mul v264 v265 rfl
  have v267 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,0,0,0,0,0,0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2]) false 30120 := B.act (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33]) v266 rfl
  have v268 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2]) false 60132 := B.mul v266 v267 rfl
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
         32,2,32,2,32,2,32,2,32,2,32,2]) false 3524 := B.act (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33]) v37 rfl
  have v270 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2]) false 63656 := B.mul v268 v269 rfl
  have v271 : B.Cell (digits [32,32,32,32,32,32,32,32,32,35]) false 210 := B.inv v10 rfl
  have v272 : B.Cell (digits [35,32,32,32,32,32,32,32,32,32]) false 212 := B.act (digits [35])
        v271 rfl
  have v273 : B.Cell (digits [33,33,33,33,33,33,33,33,33,3,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 508 := B.act (digits
        [33,33,33,33,33,33,33,33,33]) v15 rfl
  have v274 : B.Cell (digits [35,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32]) false 720 := B.mul v272 v273 rfl
  have v275 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,34,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32]) false 266 := B.act (digits
        [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) v10 rfl
  have v276 : B.Cell (digits
        [35,3,34,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 986 := B.mul
        v274 v275 rfl
  have v277 : B.Cell (digits [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,2])
        false 490 := B.inv v15 rfl
  have v278 : B.Cell (digits [35,3,34,2]) false 1476 := B.mul v276 v277 rfl
  have v279 : B.Cell (digits [35,33,35,2]) false 50 := B.act (digits [3]) v1 rfl
  have v280 : B.Cell (digits [3,35,33,35,2,2]) false 52 := B.act (digits [3]) v279 rfl
  have v281 : B.Cell (digits [35,3,33,35,2,2]) false 1528 := B.mul v278 v280 rfl
  have v282 : B.Cell (digits [35,3,33,35,3]) false 1724 := B.mul v281 v32 rfl
  have v283 : B.Cell (digits [2,34,32,2,34]) false 1724 := B.inv v282 rfl
  have v284 : B.Cell (digits [35,1,1,1]) false 50 := B.act (digits [35]) v2 rfl
  have v285 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2]) false 3332 := B.act (digits [3,33,3,33,3,33,3,33,3,33,3,33]) v37 rfl
  have v286 : B.Cell (digits [0,0,0,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2]) false 9960
        := B.mul v260 v285 rfl
  have v287 : B.Cell (digits [35,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2]) false 10010 :=
        B.mul v284 v286 rfl
  have v288 : B.Cell (digits [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,35,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2]) false 10050 := B.act (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33]) v287 rfl
  have v289 : B.Cell (digits [35,3,33,35,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2]) false 20060 := B.mul v287 v288 rfl
  have v290 : B.Cell (digits
        [2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2]) false 21784 := B.mul v283 v289 rfl
  have v291 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2]) false 21860 := B.act (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33]) v290 rfl
  have v292 : B.Cell (digits
        [2,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2]) false 43644 := B.mul v290 v291 rfl
  have v293 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2]) false 21936 := B.act (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33]) v290 rfl
  have v294 : B.Cell (digits [2,2,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,
         32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,
         2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2,32,2]) false 65580 := B.mul v292 v293
        rfl
  have v295 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,3,3]) false 65580 := B.inv v294 rfl
  have v296 : B.Cell (digits
        [3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,
         33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,
         3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33,3,33]) false 65776 := B.mul v295 v31 rfl
  have v297 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) false 129432 := B.mul
        v270 v296 rfl
  have v298 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 129432 := B.inv
        v297 rfl
  have v299 : B.Cell (digits [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 129628 :=
        B.mul v31 v298 rfl
  have v300 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 150508 :=
        B.mul v258 v299 rfl
  have v301 : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 6966 := B.act (digits
        [0,0,0,0,0,0]) v252 rfl
  have v302 : B.Cell (digits [4,8,5,9]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c22
  have v303 : B.Cell (digits [5,10,4,27]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 2)⁻¹ * ((X 5) * ((X 2) * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c26
  have v304 : B.Cell (digits [26,5,11,4]) false 48 := B.inv v303 rfl
  have v305 : B.Cell (digits [4,26,5,11]) false 50 := B.act (digits [4]) v304 rfl
  have v306 : B.Cell (digits [8,4,26,5,11,9]) false 52 := B.act (digits [8]) v305 rfl
  have v307 : B.Cell (digits [4,8,26,5,11,9]) false 100 := B.mul v302 v306 rfl
  have v308 : B.Cell (digits [8,4,9,5]) false 48 := B.inv v302 rfl
  have v309 : B.Cell (digits [4,9,5,8]) false 54 := B.act (digits [4,9,5]) v308 rfl
  have v310 : B.Cell (digits [8,10,4,9,5,8,11,9]) false 58 := B.act (digits [8,10]) v309 rfl
  have v311 : B.Cell (digits [4,8,26,9,5,8,11,9]) false 158 := B.mul v307 v310 rfl
  have v312 : B.Cell (digits [10,4,27,5]) false 50 := B.inv v305 rfl
  have v313 : B.Cell (digits [4,27,5,10]) false 56 := B.act (digits [4,27,5]) v312 rfl
  have v314 : B.Cell (digits [8,10,9,4,27,5,10,8,11,9]) false 62 := B.act (digits [8,10,9])
        v313 rfl
  have v315 : B.Cell (digits [4,8,26,9,27,5,10,8,11,9]) false 220 := B.mul v311 v314 rfl
  have v316 : B.Cell (digits [8,10,9,11,4,26,8,27,9,5]) false 220 := B.inv v315 rfl
  have v317 : B.Cell (digits [8,26,9,27]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 4) * ((X 13) * ((X 4)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c6
  have v318 : B.Cell (digits [4,8,26,9,27,5]) false 50 := B.act (digits [4]) v317 rfl
  have v319 : B.Cell (digits [8,10,9,11]) false 270 := B.mul v316 v318 rfl
  have v320 : B.Cell (digits [21,5,2,8,3,11,4,20]) false 52 := B.act (digits [21,5]) v240 rfl
  have v321 : B.Cell (digits [21,5,10,4,27,20]) false 50 := B.act (digits [21]) v303 rfl
  have v322 : B.Cell (digits [21,5,2,8,3,4,27,20]) false 102 := B.mul v320 v321 rfl
  have v323 : B.Cell (digits [20,0,21,27]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 10) * ((X 0) * ((X 10)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c2
  have v324 : B.Cell (digits [26,20,1,21]) false 48 := B.inv v323 rfl
  have v325 : B.Cell (digits [21,26,20,1]) false 50 := B.act (digits [21]) v324 rfl
  have v326 : B.Cell (digits [21,5,2,8,3,4,20,1]) false 152 := B.mul v322 v325 rfl
  have v327 : B.Cell (digits [0,21,5,2,0,3,4,20,7,1]) false 12342 := B.act (digits [0]) v204 rfl
  have v328 : B.Cell (digits [21,5,2,8,0,3,4,20,7,1]) false 12494 := B.mul v326 v327 rfl
  have v329 : B.Cell (digits [0,21,5,2,9,3,4,20]) false 152 := B.inv v326 rfl
  have v330 : B.Cell (digits [21,5,2,9,3,4,20,0]) false 166 := B.act (digits [21,5,2,9,3,4,20])
        v329 rfl
  have v331 : B.Cell (digits [0,6,21,5,2,9,3,4,20,0,7,1]) false 170 := B.act (digits [0,6])
        v330 rfl
  have v332 : B.Cell (digits [21,5,2,8,0,9,3,4,20,0,7,1]) false 12664 := B.mul v328 v331 rfl
  have v333 : B.Cell (digits [6,21,5,2,1,3,4,20]) false 12340 := B.inv v204 rfl
  have v334 : B.Cell (digits [21,5,2,1,3,4,20,6]) false 12354 := B.act (digits
        [21,5,2,1,3,4,20]) v333 rfl
  have v335 : B.Cell (digits [0,6,1,21,5,2,1,3,4,20,6,0,7,1]) false 12360 := B.act (digits
        [0,6,1]) v334 rfl
  have v336 : B.Cell (digits [21,5,2,8,0,9,1,3,4,20,6,0,7,1]) false 25024 := B.mul v332 v335 rfl
  have v337 : B.Cell (digits [0,6,1,7,21,5,2,0,8,1,9,3,4,20]) false 25024 := B.inv v336 rfl
  have v338 : B.Cell (digits [8,0,9,37]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 4) * ((X 0) * ((X 4)⁻¹ * ((X 18)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c11
  have v339 : B.Cell (digits [0,22,37]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 0) * ((X 11) * ((X 18)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c29
  have v340 : B.Cell (digits [36,23,1]) false 48 := B.inv v339 rfl
  have v341 : B.Cell (digits [0,22,1,23]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 0) * ((X 11) * ((X 0)⁻¹ * ((X 11)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c12
  have v342 : B.Cell (digits [36,1,23]) false 96 := B.mul v340 v341 rfl
  have v343 : B.Cell (digits [8,0,9,1,23]) false 144 := B.mul v338 v342 rfl
  have v344 : B.Cell (digits [21,5,2,8,0,9,1,23,3,4,20]) false 150 := B.act (digits [21,5,2])
        v343 rfl
  have v345 : B.Cell (digits [0,6,1,7,21,5,2,23,3,4,20]) false 25174 := B.mul v337 v344 rfl
  have v346 : B.Cell (digits [21,5,2,22,3,4,20,0,21,5,2,9,23,3,4,20]) false 166 := B.act
        (digits [21,5,2,22,3,4,20]) v329 rfl
  have v347 : B.Cell (digits [0,6,1,7,0,21,5,2,9,23,3,4,20]) false 25340 := B.mul v345 v346 rfl
  have v348 : B.Cell (digits [21,5,2,22,3,4,20,6,0,7,1]) false 25174 := B.inv v345 rfl
  have v349 : B.Cell (digits [6,0,7,1,21,5,2,22,3,4,20]) false 25182 := B.act (digits
        [6,0,7,1]) v348 rfl
  have v350 : B.Cell (digits [21,5,2,22,8,3,4,20,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 25198 :=
        B.act (digits [21,5,2,22,8,3,4,20]) v349 rfl
  have v351 : B.Cell (digits [0,6,1,7,0,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 50538 := B.mul
        v347 v350 rfl
  have v352 : B.Cell (digits [1,21,5,2,8,3,4,20]) false 154 := B.act (digits [1]) v326 rfl
  have v353 : B.Cell (digits [21,5,2,22,8,23,3,4,20,1,21,5,2,8,22,9,23,3,4,20]) false 172 :=
        B.act (digits [21,5,2,22,8,23,3,4,20]) v352 rfl
  have v354 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1,21,5,2,8,22,9,23,3,4,20]) false 50710 :=
        B.mul v351 v353 rfl
  have v355 : B.Cell (digits [22,0,8,1,9]) false 144 := B.inv v343 rfl
  have v356 : B.Cell (digits [0,8,1,9,22]) false 152 := B.act (digits [0,8,1,9]) v355 rfl
  have v357 : B.Cell (digits [22,8,0,8,1,9,22,9,23]) false 156 := B.act (digits [22,8]) v356 rfl
  have v358 : B.Cell (digits [8,0,9,1,8,0,8,1,9,22,9,23]) false 300 := B.mul v343 v357 rfl
  have v359 : B.Cell (digits [22,8,23,8,0,9,1,9,0,8,1,9]) false 300 := B.inv v358 rfl
  have v360 : B.Cell (digits [3,4,20,0,21,27,5,2]) false 52 := B.act (digits [3,4]) v323 rfl
  have v361 : B.Cell (digits [3,4,26,5,11,2]) false 52 := B.act (digits [3,4]) v304 rfl
  have v362 : B.Cell (digits [3,4,20,0,21,5,11,2]) false 104 := B.mul v360 v361 rfl
  have v363 : B.Cell (digits [10,2,9,3]) false 48 := B.inv v240 rfl
  have v364 : B.Cell (digits [3,10,2,9]) false 50 := B.act (digits [3]) v363 rfl
  have v365 : B.Cell (digits [3,4,20,0,21,5,2,9]) false 154 := B.mul v362 v364 rfl
  have v366 : B.Cell (digits [8,3,4,20,1,21,5,2]) false 154 := B.inv v365 rfl
  have v367 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,1,17,21,5,2]) false 168 := B.act
        (digits [3,4,20,16,21,5,2]) v366 rfl
  have v368 : B.Cell (digits [3,4,20,16,0,17,6,21,5,2]) false 1314 := B.act (digits [3,4,20])
        v113 rfl
  have v369 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,6,21,5,2]) false 1482 := B.mul v367
        v368 rfl
  have v370 : B.Cell (digits [3,4,20,6,21,1,5,2]) false 52 := B.act (digits [3,4]) v201 rfl
  have v371 : B.Cell (digits [3,4,0,5,1,2]) false 11136 := B.act (digits [3]) v196 rfl
  have v372 : B.Cell (digits [3,4,20,6,21,5,1,2]) false 11188 := B.mul v370 v371 rfl
  have v373 : B.Cell (digits [0,3,1,2]) false 1150 := B.act (digits [3]) v101 rfl
  have v374 : B.Cell (digits [3,0,2,1]) false 1150 := B.inv v373 rfl
  have v375 : B.Cell (digits [3,4,20,6,21,5,2,1]) false 12338 := B.mul v372 v374 rfl
  have v376 : B.Cell (digits [0,3,4,20,7,21,5,2]) false 12338 := B.inv v375 rfl
  have v377 : B.Cell (digits [3,4,20,7,21,5,2,0]) false 12352 := B.act (digits
        [3,4,20,7,21,5,2]) v376 rfl
  have v378 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,0]) false 13834 := B.mul v369
        v377 rfl
  have v379 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,7,17,21,5,2]) false 12352 := B.act
        (digits [3,4,20,16,21,5,2]) v376 rfl
  have v380 : B.Cell (digits [3,4,20,16,6,17,0,21,5,2]) false 54 := B.act (digits [3,4,20])
        v108 rfl
  have v381 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,0,21,5,2]) false 12406 := B.mul v379
        v380 rfl
  have v382 : B.Cell (digits [3,4,20,1,21,5,2,8]) false 168 := B.act (digits [3,4,20,1,21,5,2])
        v366 rfl
  have v383 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,21,5,2,8]) false 12574 := B.mul v381
        v382 rfl
  have v384 : B.Cell (digits [1,3,4,20,16,21,5,2,0,3,4,20,17,21,5,2,8,0]) false 12576 := B.act
        (digits [1]) v383 rfl
  have v385 : B.Cell (digits [3,4,20,16,21,5,2,8,0,3,4,20,17,21,5,2,8,0]) false 26410 := B.mul
        v378 v384 rfl
  have v386 : B.Cell (digits [1,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) false 13834 := B.inv v378 rfl
  have v387 : B.Cell (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,1]) false 13864 := B.act
        (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) v386 rfl
  have v388 : B.Cell (digits [1,9,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,1,8,0]) false 13868 :=
        B.act (digits [1,9]) v387 rfl
  have v389 : B.Cell (digits [3,4,20,16,21,5,2,8,0,9,3,4,20,17,21,5,2,1,8,0]) false 40278 :=
        B.mul v385 v388 rfl
  have v390 : B.Cell (digits [9,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) false 12574 := B.inv v383 rfl
  have v391 : B.Cell (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,9]) false 12604 := B.act
        (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) v390 rfl
  have v392 : B.Cell (digits [1,9,0,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,9,1,8,0]) false 12610
        := B.act (digits [1,9,0]) v391 rfl
  have v393 : B.Cell (digits [3,4,20,16,21,5,2,8,0,9,1,3,4,20,17,21,5,2,9,1,8,0]) false 52888
        := B.mul v389 v392 rfl
  have v394 : B.Cell (digits [1,9,0,8,3,4,20,16,21,5,2,0,8,1,9,3,4,20,17,21,5,2]) false 52888
        := B.inv v393 rfl
  have v395 : B.Cell (digits [3,4,20,16,21,5,2,0,8,1,9,3,4,20,17,21,5,2,1,9,0,8]) false 52924
        := B.act (digits [3,4,20,16,21,5,2,0,8,1,9,3,4,20,17,21,5,2]) v394 rfl
  have v396 : B.Cell (digits [1,9,0,3,4,20,16,21,5,2,0,8,1,9,3,4,20,17,21,5,2,1,9,0,8,1,8,0])
        false 52930 := B.act (digits [1,9,0]) v395 rfl
  have v397 : B.Cell (digits [3,4,20,16,21,5,2,8,0,9,0,8,1,9,3,4,20,17,21,5,2,1,9,0,8,1,8,0])
        false 93208 := B.mul v389 v396 rfl
  have v398 : B.Cell (digits
        [1,9,0,9,1,8,0,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,9,1,9,0,8,1,8,0]) false 12618 :=
        B.act (digits [1,9,0,9,1,8,0]) v391 rfl
  have v399 : B.Cell (digits
        [3,4,20,16,21,5,2,8,0,9,0,8,1,9,1,3,4,20,17,21,5,2,9,1,9,0,8,1,8,0]) false 105826 :=
        B.mul v397 v398 rfl
  have v400 : B.Cell (digits
        [1,9,0,9,1,8,0,8,3,4,20,16,21,5,2,0,8,0,9,1,8,1,9,3,4,20,17,21,5,2]) false 105826 :=
        B.inv v399 rfl
  have v401 : B.Cell (digits [22,0,0,8,1,9,22,1,23]) false 156 := B.act (digits [22,0]) v356 rfl
  have v402 : B.Cell (digits [8,0,9,0,8,1,9,22,1,23]) false 300 := B.mul v343 v401 rfl
  have v403 : B.Cell (digits [22,0,23,1]) false 48 := B.inv v341 rfl
  have v404 : B.Cell (digits [8,0,9,0,8,1,9,1]) false 348 := B.mul v402 v403 rfl
  have v405 : B.Cell (digits [3,4,20,16,21,5,2,8,0,9,0,8,1,9,1,3,4,20,17,21,5,2]) false 362 :=
        B.act (digits [3,4,20,16,21,5,2]) v404 rfl
  have v406 : B.Cell (digits [1,9,0,9,1,8,0,8]) false 106188 := B.mul v400 v405 rfl
  have v407 : B.Cell (digits [9,1,9,0,8,1,8,0]) false 106188 := B.inv v406 rfl
  have v408 : B.Cell (digits [0,8,1,8,0,9,1,9]) false 106194 := B.act (digits [8,0,8]) v407 rfl
  have v409 : B.Cell (digits [8,0,8,1,9,0,9,1]) false 106194 := B.inv v408 rfl
  have v410 : B.Cell (digits [8,0,9,1,8,0,8,1,9,9]) false 106202 := B.act (digits [8,0,9,1])
        v409 rfl
  have v411 : B.Cell (digits [22,8,23,9]) false 106502 := B.mul v359 v410 rfl
  have v412 : B.Cell (digits [21,5,2,22,8,23,9,3,4,20]) false 106508 := B.act (digits [21,5,2])
        v411 rfl
  have v413 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1]) false 157218 := B.mul v354 v412 rfl
  have v414 : B.Cell (digits [0,0,6,1,7,1,6,0,7,1]) false 157218 := B.inv v413 rfl
  have v415 : B.Cell (digits [6,0,7,0,6,1,7,1]) false 157226 := B.act (digits [6,0,7,1]) v414 rfl
  have v416 : B.Cell (digits [21,5,2,22,3,4,20,6,21,5,2,1,23,3,4,20]) false 12354 := B.act
        (digits [21,5,2,22,3,4,20]) v333 rfl
  have v417 : B.Cell (digits [0,6,1,21,5,2,1,23,3,4,20]) false 37528 := B.mul v345 v416 rfl
  have v418 : B.Cell (digits [21,5,2,22,0,3,4,20,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 25198 :=
        B.act (digits [21,5,2,22,0,3,4,20]) v349 rfl
  have v419 : B.Cell (digits [0,6,1,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 62726 := B.mul v417
        v418 rfl
  have v420 : B.Cell (digits [7,21,5,2,0,3,4,20]) false 12342 := B.act (digits [7]) v204 rfl
  have v421 : B.Cell (digits [21,5,2,22,0,23,3,4,20,7,21,5,2,0,22,1,23,3,4,20]) false 12360 :=
        B.act (digits [21,5,2,22,0,23,3,4,20]) v420 rfl
  have v422 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,22,1,23,3,4,20]) false 75086 := B.mul
        v419 v421 rfl
  have v423 : B.Cell (digits [21,5,2,22,0,23,1,3,4,20]) false 54 := B.act (digits [21,5,2])
        v403 rfl
  have v424 : B.Cell (digits [0,6,1,6,0,7,1,7]) false 75140 := B.mul v422 v423 rfl
  have v425 : B.Cell (digits [15,16,14,17,12,14]) false 50 := B.act (digits [15]) v160 rfl
  have v426 : B.Cell (digits [16,4,14,17,12,14]) false 98 := B.mul v103 v425 rfl
  have v427 : B.Cell (digits [15,13,16,5,17,15,12,14]) false 58 := B.act (digits [15,13]) v117 rfl
  have v428 : B.Cell (digits [16,4,14,5,17,15,12,14]) false 156 := B.mul v426 v427 rfl
  have v429 : B.Cell (digits [15,13,14,16,15,17,13,15,12,14]) false 60 := B.act (digits
        [15,13,14]) v162 rfl
  have v430 : B.Cell (digits [16,4,14,5,15,17,13,15,12,14]) false 216 := B.mul v428 v429 rfl
  have v431 : B.Cell (digits [15,13,14,12]) false 166 := B.act (digits [15,13]) v135 rfl
  have v432 : B.Cell (digits [16,4,14,5,15,17]) false 382 := B.mul v430 v431 rfl
  have v433 : B.Cell (digits [4,14,5,15]) false 384 := B.act (digits [17]) v432 rfl
  have v434 : B.Cell (digits [15,4,14,5]) false 386 := B.act (digits [15]) v433 rfl
  have v435 : B.Cell (digits [16,12,2,5,3,17]) false 210 := B.act (digits [16]) v172 rfl
  have v436 : B.Cell (digits [2,16,3,17]) false 98 := B.inv v27 rfl
  have v437 : B.Cell (digits [3,17,2,16]) false 102 := B.act (digits [3,17]) v436 rfl
  have v438 : B.Cell (digits [2,16,4,3,17,2,16,5,17,3]) false 108 := B.act (digits [2,16,4])
        v437 rfl
  have v439 : B.Cell (digits [16,2,4,3,17,2,16,5,17,3]) false 206 := B.mul v27 v438 rfl
  have v440 : B.Cell (digits [16,12,17,2,16,5,17,3]) false 416 := B.mul v435 v439 rfl
  have v441 : B.Cell (digits [2,16,4,17,14,3]) false 50 := B.act (digits [2]) v103 rfl
  have v442 : B.Cell (digits [16,12,17,2,14,3]) false 466 := B.mul v440 v441 rfl
  have v443 : B.Cell (digits [15,16,12,17,2,14,3,14]) false 468 := B.act (digits [15]) v442 rfl
  have v444 : B.Cell (digits [16,4,12,17,2,14,3,14]) false 516 := B.mul v103 v443 rfl
  have v445 : B.Cell (digits [15,2,15,3,16,5,17,15,2,14,3,14]) false 62 := B.act (digits
        [15,2,15,3]) v117 rfl
  have v446 : B.Cell (digits [16,4,12,5,17,15,2,14,3,14]) false 578 := B.mul v444 v445 rfl
  have v447 : B.Cell (digits [2,15,3,16,13,17]) false 466 := B.inv v442 rfl
  have v448 : B.Cell (digits [16,13,17,2,15,3]) false 472 := B.act (digits [16,13,17]) v447 rfl
  have v449 : B.Cell (digits [15,2,15,3,14,16,13,17,2,15,3,15,2,14,3,14]) false 482 := B.act
        (digits [15,2,15,3,14]) v448 rfl
  have v450 : B.Cell (digits [16,4,12,5,13,17,2,15,3,15,2,14,3,14]) false 1060 := B.mul v446
        v449 rfl
  have v451 : B.Cell (digits [15,2,15,3,14,2,14,3,16,12,4,13,5,17]) false 1060 := B.inv v450 rfl
  have v452 : B.Cell (digits [16,4,12,5,13,15,17]) false 262 := B.act (digits [16]) v138 rfl
  have v453 : B.Cell (digits [15,2,15,3,14,2,14,3,16,15,17]) false 1322 := B.mul v451 v452 rfl
  have v454 : B.Cell (digits [15,2,15,3,14,2,14,3,12]) false 1370 := B.mul v453 v160 rfl
  have v455 : B.Cell (digits [2,15,3,14,2,14,3,12,15]) false 1372 := B.act (digits [14]) v454 rfl
  have v456 : B.Cell (digits [14,2,14,3,12,15,2,15,3]) false 1378 := B.act (digits [2,14,3])
        v455 rfl
  have v457 : B.Cell (digits [13,16,12,17,2,14,3,12]) false 468 := B.act (digits [13]) v442 rfl
  have v458 : B.Cell (digits [16,14,12,17,2,14,3,12]) false 516 := B.mul v160 v457 rfl
  have v459 : B.Cell (digits [13,2,15,3,16,15,17,13,2,14,3,12]) false 62 := B.act (digits
        [13,2,15,3]) v162 rfl
  have v460 : B.Cell (digits [16,14,12,15,17,13,2,14,3,12]) false 578 := B.mul v458 v459 rfl
  have v461 : B.Cell (digits [13,2,15,3,12,16,13,17,2,15,3,13,2,14,3,12]) false 482 := B.act
        (digits [13,2,15,3,12]) v448 rfl
  have v462 : B.Cell (digits [16,14,12,15,13,17,2,15,3,13,2,14,3,12]) false 1060 := B.mul v460
        v461 rfl
  have v463 : B.Cell (digits [13,2,15,3,12,2,14,3,16,12,14,13,15,17]) false 1060 := B.inv v462 rfl
  have v464 : B.Cell (digits [16,14,12,15,13,17]) false 164 := B.act (digits [16]) v135 rfl
  have v465 : B.Cell (digits [13,2,15,3,12,2,14,3]) false 1224 := B.mul v463 v464 rfl
  have v466 : B.Cell (digits [2,15,3,13,2,14,3,12]) false 1224 := B.inv v465 rfl
  have v467 : B.Cell (digits [2,14,3,12,2,15,3,13]) false 1232 := B.act (digits [2,14,3,12])
        v466 rfl
  have v468 : B.Cell (digits [12,2,14,3,13,2,15,3]) false 1232 := B.inv v467 rfl
  have v469 : B.Cell (digits [2,14,3,13,2,15,3,12]) false 1246 := B.act (digits
        [2,14,3,13,2,15,3]) v468 rfl
  have v470 : B.Cell (digits [2,14,3,14,13,2,15,3,12,2,14,3,15,2,15,3]) false 1260 := B.act
        (digits [2,14,3,14,2,15,3]) v469 rfl
  have v471 : B.Cell (digits [14,12,2,14,3,15,2,15,3]) false 2638 := B.mul v456 v470 rfl
  have v472 : B.Cell (digits [2,14,3,14,2,15,3,13,15]) false 2638 := B.inv v471 rfl
  have v473 : B.Cell (digits [2,14,3,14,2,15,3,39]) false 2850 := B.mul v472 v136 rfl
  have v474 : B.Cell (digits [12,14,13,15]) false 162 := B.inv v135 rfl
  have v475 : B.Cell (digits [5,8,4,9]) false 50 := B.act (digits [5]) v308 rfl
  have v476 : B.Cell (digits [38,4,13,5]) false 48 := B.inv v124 rfl
  have v477 : B.Cell (digits [5,38,4,13]) false 50 := B.act (digits [5]) v476 rfl
  have v478 : B.Cell (digits [8,5,38,4,13,9]) false 52 := B.act (digits [8]) v477 rfl
  have v479 : B.Cell (digits [5,8,38,4,13,9]) false 102 := B.mul v475 v478 rfl
  have v480 : B.Cell (digits [8,5,9,4]) false 50 := B.inv v475 rfl
  have v481 : B.Cell (digits [5,9,4,8]) false 56 := B.act (digits [5,9,4]) v480 rfl
  have v482 : B.Cell (digits [8,12,5,9,4,8,13,9]) false 60 := B.act (digits [8,12]) v481 rfl
  have v483 : B.Cell (digits [5,8,38,9,4,8,13,9]) false 162 := B.mul v479 v482 rfl
  have v484 : B.Cell (digits [12,5,39,4]) false 50 := B.inv v477 rfl
  have v485 : B.Cell (digits [5,39,4,12]) false 56 := B.act (digits [5,39,4]) v484 rfl
  have v486 : B.Cell (digits [8,12,9,5,39,4,12,8,13,9]) false 62 := B.act (digits [8,12,9])
        v485 rfl
  have v487 : B.Cell (digits [5,8,38,9,39,4,12,8,13,9]) false 224 := B.mul v483 v486 rfl
  have v488 : B.Cell (digits [8,12,9,13,5,38,8,39,9,4]) false 224 := B.inv v487 rfl
  have v489 : B.Cell (digits [38,8,39,9]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 19) * ((X 4) * ((X 19)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c23
  have v490 : B.Cell (digits [8,38,9,39]) false 48 := B.inv v489 rfl
  have v491 : B.Cell (digits [5,8,38,9,39,4]) false 50 := B.act (digits [5]) v490 rfl
  have v492 : B.Cell (digits [8,12,9,13]) false 274 := B.mul v488 v491 rfl
  have v493 : B.Cell (digits [12,8,13,9]) false 274 := B.inv v492 rfl
  have v494 : B.Cell (digits [8,18,9,19]) false 48 := B.inv v222 rfl
  have v495 : B.Cell (digits [19,8,18,9]) false 50 := B.act (digits [19]) v494 rfl
  have v496 : B.Cell (digits [18,21,5,2,19,8,18,9,3,4,20,19]) false 58 := B.act (digits
        [18,21,5,2]) v495 rfl
  have v497 : B.Cell (digits [18,21,5,2,8,3,4,20,1,19]) false 154 := B.act (digits [18]) v326 rfl
  have v498 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,1,19]) false 212 := B.mul v496 v497 rfl
  have v499 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,19,1]) false 13874 := B.mul v498 v93 rfl
  have v500 : B.Cell (digits [0,18,21,5,2,19,0,18,3,4,20,19,7,1]) false 26064 := B.act (digits
        [0]) v208 rfl
  have v501 : B.Cell (digits [18,21,5,2,19,8,0,18,3,4,20,19,7,1]) false 39938 := B.mul v499
        v500 rfl
  have v502 : B.Cell (digits [0,18,21,5,2,19,9,18,3,4,20,19]) false 13874 := B.inv v499 rfl
  have v503 : B.Cell (digits [18,21,5,2,19,9,18,3,4,20,19,0]) false 13896 := B.act (digits
        [18,21,5,2,19,9,18,3,4,20,19]) v502 rfl
  have v504 : B.Cell (digits [0,6,18,21,5,2,19,9,18,3,4,20,19,0,7,1]) false 13900 := B.act
        (digits [0,6]) v503 rfl
  have v505 : B.Cell (digits [18,21,5,2,19,8,0,9,18,3,4,20,19,0,7,1]) false 53838 := B.mul v501
        v504 rfl
  have v506 : B.Cell (digits [6,18,21,5,2,19,1,18,3,4,20,19]) false 26062 := B.inv v208 rfl
  have v507 : B.Cell (digits [18,21,5,2,19,1,18,3,4,20,19,6]) false 26084 := B.act (digits
        [18,21,5,2,19,1,18,3,4,20,19]) v506 rfl
  have v508 : B.Cell (digits [0,6,1,18,21,5,2,19,1,18,3,4,20,19,6,0,7,1]) false 26090 := B.act
        (digits [0,6,1]) v507 rfl
  have v509 : B.Cell (digits [18,21,5,2,19,8,0,9,1,18,3,4,20,19,6,0,7,1]) false 79928 := B.mul
        v505 v508 rfl
  have v510 : B.Cell (digits [0,6,1,7,18,21,5,2,19,0,8,1,9,18,3,4,20,19]) false 79928 := B.inv
        v509 rfl
  have v511 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,0,8,1,9]) false 79938 := B.act
        (digits [18,3,4,20,19]) v510 rfl
  have v512 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 80082 := B.mul v511
        v343 rfl
  have v513 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,0,8,1,9]) false 25030 := B.act (digits
        [3,4,20]) v337 rfl
  have v514 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 25174 := B.mul v513 v343 rfl
  have v515 : B.Cell (digits [6,4,26,5,11,7]) false 52 := B.act (digits [6]) v305 rfl
  have v516 : B.Cell (digits [4,6,26,5,11,7]) false 322 := B.mul v153 v515 rfl
  have v517 : B.Cell (digits [4,7,5,6]) false 276 := B.act (digits [4,7,5]) v154 rfl
  have v518 : B.Cell (digits [6,10,4,7,5,6,11,7]) false 280 := B.act (digits [6,10]) v517 rfl
  have v519 : B.Cell (digits [4,6,26,7,5,6,11,7]) false 602 := B.mul v516 v518 rfl
  have v520 : B.Cell (digits [6,10,7,4,27,5,10,6,11,7]) false 62 := B.act (digits [6,10,7])
        v313 rfl
  have v521 : B.Cell (digits [4,6,26,7,27,5,10,6,11,7]) false 664 := B.mul v519 v520 rfl
  have v522 : B.Cell (digits [6,10,7,11,4,26,6,27,7,5]) false 664 := B.inv v521 rfl
  have v523 : B.Cell (digits [6,20,0,21,27,7]) false 50 := B.act (digits [6]) v323 rfl
  have v524 : B.Cell (digits [20,8,0,21,27,7]) false 98 := B.mul v216 v523 rfl
  have v525 : B.Cell (digits [20,9,21,6]) false 54 := B.act (digits [20,9,21]) v217 rfl
  have v526 : B.Cell (digits [6,26,20,9,21,6,27,7]) false 58 := B.act (digits [6,26]) v525 rfl
  have v527 : B.Cell (digits [20,8,0,9,21,6,27,7]) false 156 := B.mul v524 v526 rfl
  have v528 : B.Cell (digits [20,1,21,26]) false 54 := B.act (digits [20,1,21]) v324 rfl
  have v529 : B.Cell (digits [6,26,7,20,1,21,26,6,27,7]) false 60 := B.act (digits [6,26,7])
        v528 rfl
  have v530 : B.Cell (digits [20,8,0,9,1,21,26,6,27,7]) false 216 := B.mul v527 v529 rfl
  have v531 : B.Cell (digits [6,26,7,27,20,0,8,1,9,21]) false 216 := B.inv v530 rfl
  have v532 : B.Cell (digits [20,8,0,9,1,23,21]) false 146 := B.act (digits [20]) v343 rfl
  have v533 : B.Cell (digits [6,26,7,27,20,23,21]) false 362 := B.mul v531 v532 rfl
  have v534 : B.Cell (digits [20,22,21,25]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 10) * ((X 11) * ((X 10)⁻¹ * ((X 12)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c15
  have v535 : B.Cell (digits [6,26,7,27,25]) false 410 := B.mul v533 v534 rfl
  have v536 : B.Cell (digits [4,6,26,7,27,25,5]) false 412 := B.act (digits [4]) v535 rfl
  have v537 : B.Cell (digits [6,10,7,11,4,25,5]) false 1076 := B.mul v522 v536 rfl
  have v538 : B.Cell (digits [4,22,0,8,1,9,5]) false 146 := B.act (digits [4]) v355 rfl
  have v539 : B.Cell (digits [8,4,0,5,1,9]) false 11136 := B.act (digits [8]) v196 rfl
  have v540 : B.Cell (digits [4,8,0,5,1,9]) false 11184 := B.mul v302 v539 rfl
  have v541 : B.Cell (digits [8,0,4,9,5,8,1,9]) false 58 := B.act (digits [8,0]) v309 rfl
  have v542 : B.Cell (digits [4,8,0,9,5,8,1,9]) false 11242 := B.mul v540 v541 rfl
  have v543 : B.Cell (digits [4,1,5,0]) false 11140 := B.act (digits [4,1,5]) v197 rfl
  have v544 : B.Cell (digits [8,0,9,4,1,5,0,8,1,9]) false 11146 := B.act (digits [8,0,9]) v543 rfl
  have v545 : B.Cell (digits [4,8,0,9,1,5,0,8,1,9]) false 22388 := B.mul v542 v544 rfl
  have v546 : B.Cell (digits [4,22,5,0,8,1,9]) false 22534 := B.mul v538 v545 rfl
  have v547 : B.Cell (digits [4,22,5,23]) false 22678 := B.mul v546 v343 rfl
  have v548 : B.Cell (digits [22,4,23,5]) false 22678 := B.inv v547 rfl
  have v549 : B.Cell (digits [23,4,22,5]) false 22680 := B.act (digits [23]) v547 rfl
  have v550 : B.Cell (digits [4,22,24,5,23,4,22,25,23,5]) false 22688 := B.act (digits
        [4,22,24,5]) v549 rfl
  have v551 : B.Cell (digits [22,4,24,5,23,4,22,25,23,5]) false 45366 := B.mul v548 v550 rfl
  have v552 : B.Cell (digits [22,24,23,29]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 11) * ((X 12) * ((X 11)⁻¹ * ((X 14)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c24
  have v553 : B.Cell (digits [28,25,11]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 14) * ((X 12)⁻¹ * ((X 5)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c25
  have v554 : B.Cell (digits [22,24,23,25,11]) false 96 := B.mul v552 v553 rfl
  have v555 : B.Cell (digits [4,22,24,23,25,11,5]) false 98 := B.act (digits [4]) v554 rfl
  have v556 : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 45464 := B.mul v551 v555 rfl
  have v557 : B.Cell (digits [5,11,4,26]) false 54 := B.act (digits [5,11,4]) v304 rfl
  have v558 : B.Cell (digits [26,18,5,11,4,26,19,27]) false 58 := B.act (digits [26,18]) v557 rfl
  have v559 : B.Cell (digits [5,10,4,18,5,11,4,26,19,27]) false 106 := B.mul v303 v558 rfl
  have v560 : B.Cell (digits [26,18,27,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false 114 :=
        B.act (digits [26,18,27,19]) v559 rfl
  have v561 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false
        220 := B.mul v559 v560 rfl
  have v562 : B.Cell (digits [26,18,27,31]) false 48 := by
    apply (good _ _).mpr
    change R 48 ((X 13) * ((X 9) * ((X 13)⁻¹ * ((X 15)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c27
  have v563 : B.Cell (digits [30,19,26,18,27,31,18,31]) false 52 := B.act (digits [30,19]) v562 rfl
  have v564 : B.Cell (digits [26,18,27,19,26,18,27,31,18,31]) false 100 := B.mul v562 v563 rfl
  have v565 : B.Cell (digits [30,19,30,19]) true 48 := by
    apply (odd _ _).mpr
    change R 48 ((X 15) * ((X 9)⁻¹ * ((X 15) * ((X 9)⁻¹ * (1))))) j
    simpa only [mul_assoc, mul_one] using h.c28
  have v566 : B.Cell (digits [26,18,27,19,26,18,27,19]) true 148 := B.mul v564 v565 rfl
  have v567 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,19]) true 368 := B.mul v561
        v566 rfl
  have v568 : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 370 := B.act
        (digits [4]) v567 rfl
  have v569 : B.Cell (digits [4,18,5,10,4,19,5,11,4,18,5,10,4,19,5,11]) true 370 := B.inv v568 rfl
  have v570 : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 380 := B.act
        (digits [10,4,19,5,11]) v569 rfl
  have v571 : B.Cell (digits [15,4,12,5,13]) false 262 := B.act (digits [15]) v138 rfl
  have v572 : B.Cell (digits [18,3,4,20,3,4,20,0,19,1,18,21,5,2,21,5,2,19]) false 13678 :=
        B.act (digits [18,3,4,20,3,4,20,19]) v93 rfl
  have v573 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,19,9]) false 13884 := B.act (digits
        [18,3,4,20,19]) v502 rfl
  have v574 : B.Cell (digits [8,18,21,5,2,19,7,18,3,4,20,19]) false 1904 := B.inv v223 rfl
  have v575 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,21,5,2,19,7,18,3,4,20,19]) false 15788
        := B.mul v573 v574 rfl
  have v576 : B.Cell (digits [18,3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,19,7]) false 15798 :=
        B.act (digits [18,3,4,20,19]) v575 rfl
  have v577 : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 29476 := B.mul v572
        v576 rfl
  have v578 : B.Cell (digits [3,4,20,3,4,20,19,0,18,1,21,5,2,21,5,2]) false 13676 := B.act
        (digits [3,4,20,3,4,20]) v95 rfl
  have v579 : B.Cell (digits [8,21,5,2,7,3,4,20]) false 1796 := B.inv v219 rfl
  have v580 : B.Cell (digits [3,4,20,0,21,5,2,21,5,2,7,3,4,20]) false 1950 := B.mul v365 v579 rfl
  have v581 : B.Cell (digits [3,4,20,3,4,20,0,21,5,2,21,5,2,7]) false 1956 := B.act (digits
        [3,4,20]) v580 rfl
  have v582 : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 15632 := B.mul v578
        v581 rfl
  have v583 : B.Cell (digits [18,3,4,20,3,4,20,6,19,7,18,21,5,2,21,5,2,19]) false 64 := B.act
        (digits [18,3,4,20,3,4,20,19]) v207 rfl
  have v584 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,19,1]) false 26072 := B.act (digits
        [18,3,4,20,19]) v506 rfl
  have v585 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,21,5,2,19,9,18,3,4,20,19]) false 39946
        := B.mul v584 v502 rfl
  have v586 : B.Cell (digits [18,3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,19,9]) false 39956 :=
        B.act (digits [18,3,4,20,19]) v585 rfl
  have v587 : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 40020 := B.mul v583
        v586 rfl
  have v588 : B.Cell (digits [3,4,20,3,4,20,19,6,18,7,21,5,2,21,5,2]) false 62 := B.act (digits
        [3,4,20,3,4,20]) v210 rfl
  have v589 : B.Cell (digits [3,4,20,6,21,5,2,21,5,2,9,3,4,20]) false 12490 := B.mul v375 v329 rfl
  have v590 : B.Cell (digits [3,4,20,3,4,20,6,21,5,2,21,5,2,9]) false 12496 := B.act (digits
        [3,4,20]) v589 rfl
  have v591 : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 12558 := B.mul v588
        v590 rfl
  have v592 : B.Cell (digits [0,18,6,19,7,1]) false 50 := B.act (digits [0]) v207 rfl
  have v593 : B.Cell (digits [18,0,6,19,7,1]) false 13712 := B.mul v93 v592 rfl
  have v594 : B.Cell (digits [0,6,18,1,19,0,7,1]) false 13672 := B.act (digits [0,6]) v225 rfl
  have v595 : B.Cell (digits [18,0,6,1,19,0,7,1]) false 27384 := B.mul v593 v594 rfl
  have v596 : B.Cell (digits [18,7,19,6]) false 54 := B.act (digits [18,7,19]) v209 rfl
  have v597 : B.Cell (digits [0,6,1,18,7,19,6,0,7,1]) false 60 := B.act (digits [0,6,1]) v596 rfl
  have v598 : B.Cell (digits [18,0,6,1,7,19,6,0,7,1]) false 27444 := B.mul v595 v597 rfl
  have v599 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,19,6,0,7,1,18,3,4,20,3,4,20,19]) false
        27460 := B.act (digits [18,21,5,2,21,5,2,19]) v598 rfl
  have v600 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,19,7,18,3,4,20,19]) false 26072
        := B.act (digits [18,21,5,2,19]) v208 rfl
  have v601 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,3,4,20,19,9]) false 27976 :=
        B.mul v600 v223 rfl
  have v602 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,19,9,18,3,4,20,19]) false 1914 :=
        B.act (digits [18,21,5,2,19]) v223 rfl
  have v603 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1]) false 15788 :=
        B.mul v602 v499 rfl
  have v604 : B.Cell (digits [8,18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1,9]) false 15790 :=
        B.act (digits [8]) v603 rfl
  have v605 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,18,3,4,20,3,4,20,19,1,9]) false 43766 :=
        B.mul v601 v604 rfl
  have v606 : B.Cell (digits [8,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) false 27976 :=
        B.inv v601 rfl
  have v607 : B.Cell (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8]) false 28010 :=
        B.act (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) v606 rfl
  have v608 : B.Cell (digits [8,0,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8,1,9]) false 28014
        := B.act (digits [8,0]) v607 rfl
  have v609 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,18,3,4,20,3,4,20,19,8,1,9]) false 71780
        := B.mul v605 v608 rfl
  have v610 : B.Cell (digits [0,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) false 15788 :=
        B.inv v603 rfl
  have v611 : B.Cell (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0]) false 15822 :=
        B.act (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) v610 rfl
  have v612 : B.Cell (digits [8,0,9,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        15828 := B.act (digits [8,0,9]) v611 rfl
  have v613 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        87608 := B.mul v609 v612 rfl
  have v614 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,0,8,1,9]) false 115068
        := B.mul v599 v613 rfl
  have v615 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 115212 :=
        B.mul v614 v343 rfl
  have v616 : B.Cell (digits [0,19,6,18,7,1]) false 52 := B.act (digits [0]) v210 rfl
  have v617 : B.Cell (digits [19,0,6,18,7,1]) false 13716 := B.mul v95 v616 rfl
  have v618 : B.Cell (digits [0,19,1,18]) false 13664 := B.inv v95 rfl
  have v619 : B.Cell (digits [19,1,18,0]) false 13670 := B.act (digits [19,1,18]) v618 rfl
  have v620 : B.Cell (digits [0,6,19,1,18,0,7,1]) false 13674 := B.act (digits [0,6]) v619 rfl
  have v621 : B.Cell (digits [19,0,6,1,18,0,7,1]) false 27390 := B.mul v617 v620 rfl
  have v622 : B.Cell (digits [6,19,7,18]) false 50 := B.inv v210 rfl
  have v623 : B.Cell (digits [19,7,18,6]) false 56 := B.act (digits [19,7,18]) v622 rfl
  have v624 : B.Cell (digits [0,6,1,19,7,18,6,0,7,1]) false 62 := B.act (digits [0,6,1]) v623 rfl
  have v625 : B.Cell (digits [19,0,6,1,7,18,6,0,7,1]) false 27452 := B.mul v621 v624 rfl
  have v626 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,6,0,7,1,3,4,20,3,4,20]) false 27464
        := B.act (digits [21,5,2,21,5,2]) v625 rfl
  have v627 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,7,3,4,20]) false 12346 := B.act (digits
        [21,5,2]) v204 rfl
  have v628 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,3,4,20,9]) false 14142 := B.mul v627 v219 rfl
  have v629 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,9,3,4,20]) false 1802 := B.act (digits
        [21,5,2]) v219 rfl
  have v630 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,3,4,20,1]) false 1954 := B.mul v629 v326 rfl
  have v631 : B.Cell (digits [8,21,5,2,21,5,2,6,3,4,20,3,4,20,1,9]) false 1956 := B.act (digits
        [8]) v630 rfl
  have v632 : B.Cell (digits [21,5,2,21,5,2,0,6,3,4,20,3,4,20,1,9]) false 16098 := B.mul v628
        v631 rfl
  have v633 : B.Cell (digits [8,21,5,2,21,5,2,1,3,4,20,3,4,20]) false 14142 := B.inv v628 rfl
  have v634 : B.Cell (digits [21,5,2,21,5,2,1,3,4,20,3,4,20,8]) false 14168 := B.act (digits
        [21,5,2,21,5,2,1,3,4,20,3,4,20]) v633 rfl
  have v635 : B.Cell (digits [8,0,21,5,2,21,5,2,1,3,4,20,3,4,20,8,1,9]) false 14172 := B.act
        (digits [8,0]) v634 rfl
  have v636 : B.Cell (digits [21,5,2,21,5,2,0,6,1,3,4,20,3,4,20,8,1,9]) false 30270 := B.mul
        v632 v635 rfl
  have v637 : B.Cell (digits [0,21,5,2,21,5,2,7,3,4,20,3,4,20]) false 1954 := B.inv v630 rfl
  have v638 : B.Cell (digits [21,5,2,21,5,2,7,3,4,20,3,4,20,0]) false 1980 := B.act (digits
        [21,5,2,21,5,2,7,3,4,20,3,4,20]) v637 rfl
  have v639 : B.Cell (digits [8,0,9,21,5,2,21,5,2,7,3,4,20,3,4,20,0,8,1,9]) false 1986 := B.act
        (digits [8,0,9]) v638 rfl
  have v640 : B.Cell (digits [21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,0,8,1,9]) false 32256 :=
        B.mul v636 v639 rfl
  have v641 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,0,8,1,9]) false 59720
        := B.mul v626 v640 rfl
  have v642 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 59864 :=
        B.mul v641 v343 rfl
  constructor
  · have b : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 157226 :=
      B.rest v208 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X
        1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))))))))))) 1 at v
    change R 157226 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X
        10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) 1
    have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X 10)⁻¹ *
        (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
        ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ *
        (1))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [21,5,2,0,3,4,20,7]) false 157226 :=
      B.rest v204 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
        3)⁻¹ * (1))))))))) 1 at v
    change R 157226 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
        ((X 3))⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
        3))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
        3)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 157226 :=
      B.rest v223 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X
        1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))))))))))) 1 at v
    change R 157226 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X
        10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) 1
    have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X 10)⁻¹ *
        (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
        ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ *
        (1))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [21,5,2,6,3,4,20,9]) false 157226 :=
      B.rest v219 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
        4)⁻¹ * (1))))))))) 1 at v
    change R 157226 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
        ((X 4))⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
        4))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
        4)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X
        2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
    have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ *
        (X 1))⁻¹ * ((X 9))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ *
        (X 1) * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) *
        (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 157226 :=
      B.rest v237 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
        ((X 0)⁻¹ * ((X 9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
        (1))))))))))))))))) 1 at v
    change R 157226 (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
        0)⁻¹) * ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
        0)⁻¹)⁻¹) 1
    have hw : (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) *
        ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹) =
        ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
        9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
        (1))))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 157226 :=
      B.rest v239 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
        ((X 0)⁻¹ * ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
        (1))))))))))))))))) 1 at v
    change R 157226 (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
        0)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
        0)⁻¹)⁻¹) 1
    have hw : (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)
        * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹)
        = ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
        ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
        (1))))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [2,8,3,11]) false 157226 :=
      B.rest v240 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,8,3,11]) false 157226 :=
      B.rest v240 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,4,3,13]) false 157226 :=
      B.rest v163 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,4,3,13]) false 157226 :=
      B.rest v163 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 157226 :=
      B.rest v300 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
        ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
        0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
        (1))))))))))))))))))))))) 1 at v
    change R 157226 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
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
  · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 157226 :=
      B.rest v300 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
        ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
        0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
        (1))))))))))))))))))))))) 1 at v
    change R 157226 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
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
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
    have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
    have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 157226 :=
      B.rest v301 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
        ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
        at v
    change R 157226 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
        0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
    have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
        (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
        * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
        0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 157226 :=
      B.rest v301 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
        ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
        at v
    change R 157226 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
        0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
    have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
        (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
        * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
        0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [2,2,2]) false 157226 :=
      B.rest v31 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
    change R 157226 (((X 1)) * ((X 1)) * ((X 1))) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,2,2]) false 157226 :=
      B.rest v31 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
    change R 157226 (((X 1)) * ((X 1)) * ((X 1))) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,6,3,7]) false 157226 :=
      B.rest v169 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [2,6,3,7]) false 157226 :=
      B.rest v169 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [8,10,9,11]) false 157226 :=
      B.rest v319 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [8,10,9,11]) false 157226 :=
      B.rest v319 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
    have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
    have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 157226 :=
      B.rest v415 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
        0)⁻¹ * (1))))))))) 1 at v
    change R 157226 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
        * (X 3)⁻¹) * ((X 0))⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
        3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
        * ((X 0)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 157226 :=
      B.rest v415 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
        0)⁻¹ * (1))))))))) 1 at v
    change R 157226 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
        * (X 3)⁻¹) * ((X 0))⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
        3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
        * ((X 0)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 157226 :=
      B.rest v424 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
        3)⁻¹ * (1))))))))) 1 at v
    change R 157226 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
        (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
        3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
        0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 157226 :=
      B.rest v424 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
        3)⁻¹ * (1))))))))) 1 at v
    change R 157226 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
        (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
        3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
        0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
    have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
    have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [15,4,14,5]) false 157226 :=
      B.rest v434 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [15,4,14,5]) false 157226 :=
      B.rest v434 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
    have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
    have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 157226 :=
      B.rest v473 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
        19)⁻¹ * (1))))))))) 1 at v
    change R 157226 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
        19))⁻¹) 1
    have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
        = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
        (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 157226 :=
      B.rest v473 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
        19)⁻¹ * (1))))))))) 1 at v
    change R 157226 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
        19))⁻¹) 1
    have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
        = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
        (1))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [12,14,13,15]) false 157226 :=
      B.rest v474 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [12,14,13,15]) false 157226 :=
      B.rest v474 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,0,5,1]) false 157226 :=
      B.rest v196 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,0,5,1]) false 157226 :=
      B.rest v196 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,6,5,7]) false 157226 :=
      B.rest v153 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,6,5,7]) false 157226 :=
      B.rest v153 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,8,5,9]) false 157226 :=
      B.rest v302 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [4,8,5,9]) false 157226 :=
      B.rest v302 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [12,8,13,9]) false 157226 :=
      B.rest v493 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [12,8,13,9]) false 157226 :=
      B.rest v493 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
    change R 157226 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 157226 :=
      B.rest v512 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X
        0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ *
        (1)))))))))))))))) 1 at v
    change R 157226 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X
        0)⁻¹ * (X 3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) 1
    have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X
        3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) = ((X 9) * ((X
        1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) *
        ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 157226 :=
      B.rest v514 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
        10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) 1 at v
    change R 157226 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X
        10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 10)⁻¹
        * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) = ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X
        0)⁻¹ * ((X 3)⁻¹ * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
    have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
    have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 157226 :=
      B.rest v537 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
        (1)))))))) 1 at v
    change R 157226 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
        ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 157226 :=
      B.rest v537 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
        (1)))))))) 1 at v
    change R 157226 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
        ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
        11))⁻¹) 1
    have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
        (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
        11))⁻¹) 1
    have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
        (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 157226 :=
      B.rest v556 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ *
        ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
    change R 157226 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
        11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
        ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
        2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 157226 :=
      B.rest v556 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ *
        ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
    change R 157226 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
        11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
        ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
        2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) 1
    have hw : (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) *
        (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
    have hw : (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) * (X
        2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X
        9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
    have hw : (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9)⁻¹ *
        (X 2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 157226 :=
      B.rest v568 rfl (by decide)
    have v := (odd _ _).mp b
    change R 157226 ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X
        2)⁻¹ * ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ *
        (1))))))))))))))))) j at v
    change R 157226 (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)
        * ((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) j
    have hw : (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X
        5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = ((X 5) *
        ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5) * ((X 2)
        * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * (1))))))))))))))))) :=
        by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 157226 :=
      B.rest v570 rfl (by decide)
    have v := (odd _ _).mp b
    change R 157226 ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X
        2)⁻¹ * ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ *
        (1))))))))))))))))) j at v
    change R 157226 (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹)
        * ((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) j
    have hw : (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X
        5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = ((X 5) *
        ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5) * ((X 2)
        * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * (1))))))))))))))))) :=
        by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
        3)⁻¹)⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
        (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
        3)⁻¹)⁻¹) 1
    have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
        (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [15,4,12,5,13]) false 157226 :=
      B.rest v571 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
    change R 157226 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
    have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
        * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [15,4,12,5,13]) false 157226 :=
      B.rest v571 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
    change R 157226 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
    have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
        * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [12,14,39]) false 157226 :=
      B.rest v126 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
    change R 157226 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits [12,14,39]) false 157226 :=
      B.rest v126 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
    change R 157226 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
    simpa only [mul_assoc,mul_one] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
        2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X
        2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
    have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ *
        (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X
        1))⁻¹ * ((X 9))⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits []) false 157226 :=
      B.rest v224 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 (1) 1 at v
    change R 157226 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) *
        ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1)
        * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9)
        * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X
        9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 157226 :=
      B.rest v577 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0)
        * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
        (1))))))))))))))))) 1 at v
    change R 157226 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹
        * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
        ((X 3))⁻¹) 1
    have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
        0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
        3))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) *
        ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
        (1))))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 157226 :=
      B.rest v582 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
        0) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹
        * (1))))))))))))))))) 1 at v
    change R 157226 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
  · have b : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 157226 :=
      B.rest v587 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3)
        * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
        (1))))))))))))))))) 1 at v
    change R 157226 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹
        * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
        ((X 4))⁻¹) 1
    have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
        3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
        4))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3) *
        ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
        (1))))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v
  · have b : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 157226 :=
      B.rest v591 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
        3) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 4)⁻¹
        * (1))))))))))))))))) 1 at v
    change R 157226 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
  · have b : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 157226 :=
      B.rest v615 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
        ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2)
        * ((X 10) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
    change R 157226 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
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
  · have b : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 157226 :=
      B.rest v642 rfl (by decide)
    have v := (good _ _).mp b
    change R 157226 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ *
        ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹
        * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
    change R 157226 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
        ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
        10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 11))⁻¹) 1
    have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X 0)
        * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ *
        (X 2)⁻¹ * (X 1))⁻¹ * ((X 11))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹
        * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X
        2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) := by
      simp [mul_assoc]
    simpa only [hw] using v

theorem transfer_vector {d k : ℕ} {η : ℝ} {Z : Rect d k}
    {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Step η Z Z (X i) (Y i)) (he : 0 ≤ η)
    (h : Rows (Bound Z η 48) X (-1)) :
    Arch.Seed (Bound Z η 157226) (restore X) (-1) :=
  recover X (metricBook m he) (-1) (Bound Z η) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) h

/-- The multiplicative price of the substitution. -/
def factor : ℕ := 4096

theorem return_to_seed {d k : ℕ} {η : ℝ} {Z : Rect d k}
    {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Step η Z Z (X i) (Y i)) (he : 0 ≤ η)
    (h : Rows (Bound Z η 48) X (-1)) :
    (∀ i, Step (factor*η) Z Z (restore X i) (restore Y i)) ∧
      Arch.Seed (Bound Z (factor*η) 48) (restore X) (-1) := by
  constructor
  · intro i
    fin_cases i
    · exact (moves (m 0)).weaken (j := factor) (by decide) he
    · exact (moves (m 1)).weaken (j := factor) (by decide) he
    · exact (moves (m 2)).weaken (j := factor) (by decide) he
    · exact (((((moves (m 9)).mul (moves (m 10)).inv).mul (moves (m 2)).inv).mul (moves (m
        1))).mul (moves (m 9)).inv).weaken (j := factor) (by decide) he
    · exact (moves (m 3)).weaken (j := factor) (by decide) he
    · exact (moves (m 4)).weaken (j := factor) (by decide) he
    · exact (moves (m 5)).weaken (j := factor) (by decide) he
    · exact (moves (m 6)).weaken (j := factor) (by decide) he
    · exact (moves (m 7)).weaken (j := factor) (by decide) he
    · exact (((moves (m 1)).mul (moves (m 7))).mul (moves (m 1)).inv).weaken (j := factor) (by
        decide) he
    · exact (moves (m 9)).weaken (j := factor) (by decide) he
    · exact ((((moves (m 0)).mul (moves (m 3))).mul (moves (m 0)).inv).mul (moves (m
        3)).inv).weaken (j := factor) (by decide) he
    · exact (moves (m 11)).weaken (j := factor) (by decide) he
    · exact (((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).weaken (j := factor) (by
        decide) he
    · exact (((moves (m 2)).mul (moves (m 9))).mul (moves (m 2)).inv).weaken (j := factor) (by
        decide) he
    · exact (((moves (m 2)).mul (moves (m 5))).mul (moves (m 2)).inv).weaken (j := factor) (by
        decide) he
    · exact (((((moves (m 5)).mul (moves (m 2))).mul (moves (m 9))).mul (moves (m 2)).inv).mul
        (moves (m 5)).inv).weaken (j := factor) (by decide) he
    · exact (((((((moves (m 1)).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m
        0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).weaken (j
        := factor) (by decide) he
    · exact (((moves (m 0)).mul (moves (m 0))).mul (moves (m 0))).weaken (j := factor) (by
        decide) he
    · exact (((moves (m 3)).mul (moves (m 0))).mul (moves (m 3)).inv).weaken (j := factor) (by
        decide) he
    · exact (((moves (m 6)).mul (moves (m 2))).mul (moves (m 6)).inv).weaken (j := factor) (by
        decide) he
    · exact (moves (m 19)).weaken (j := factor) (by decide) he
    · exact ((((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).mul (moves (m
        11))).weaken (j := factor) (by decide) he
    · exact ((moves (m 5)).mul (moves (m 3))).weaken (j := factor) (by decide) he
    · exact (moves (m 0)).weaken (j := factor) (by decide) he
    · exact (moves (m 1)).weaken (j := factor) (by decide) he
    · exact (moves (m 2)).weaken (j := factor) (by decide) he
    · exact (((moves (m 10)).inv.mul (moves (m 2)).inv).mul (moves (m 1))).weaken (j := factor)
        (by decide) he
    · exact (moves (m 3)).weaken (j := factor) (by decide) he
    · exact (moves (m 4)).weaken (j := factor) (by decide) he
    · exact (moves (m 5)).weaken (j := factor) (by decide) he
    · exact (moves (m 6)).weaken (j := factor) (by decide) he
    · exact (moves (m 7)).weaken (j := factor) (by decide) he
    · exact (((moves (m 1)).mul (moves (m 7))).mul (moves (m 1)).inv).weaken (j := factor) (by
        decide) he
    · exact (moves (m 9)).inv.weaken (j := factor) (by decide) he
    · exact ((((moves (m 0)).mul (moves (m 3))).mul (moves (m 0)).inv).mul (moves (m
        3)).inv).weaken (j := factor) (by decide) he
    · exact (moves (m 11)).weaken (j := factor) (by decide) he
    · exact (((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).weaken (j := factor) (by
        decide) he
    · exact (((moves (m 2)).mul (moves (m 9)).inv).mul (moves (m 2)).inv).weaken (j := factor)
        (by decide) he
    · exact (((moves (m 2)).mul (moves (m 5))).mul (moves (m 2)).inv).weaken (j := factor) (by
        decide) he
    · exact (((((moves (m 5)).mul (moves (m 2))).mul (moves (m 9)).inv).mul (moves (m
        2)).inv).mul (moves (m 5)).inv).weaken (j := factor) (by decide) he
    · exact (((((((moves (m 1)).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m
        0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).mul (moves (m 0)).inv).weaken (j
        := factor) (by decide) he
    · exact (((moves (m 0)).mul (moves (m 0))).mul (moves (m 0))).weaken (j := factor) (by
        decide) he
    · exact (((moves (m 3)).mul (moves (m 0))).mul (moves (m 3)).inv).weaken (j := factor) (by
        decide) he
    · exact (((moves (m 6)).mul (moves (m 2))).mul (moves (m 6)).inv).weaken (j := factor) (by
        decide) he
    · exact (moves (m 19)).weaken (j := factor) (by decide) he
    · exact ((((moves (m 2)).mul (moves (m 12))).mul (moves (m 2)).inv).mul (moves (m
        11))).weaken (j := factor) (by decide) he
    · exact ((moves (m 5)).mul (moves (m 3))).weaken (j := factor) (by decide) he
  · have a := transfer_vector m he h
    constructor
    · exact Fuse.rescale a.c0 (by decide) he
    · exact Fuse.rescale a.c1 (by decide) he
    · exact Fuse.rescale a.c2 (by decide) he
    · exact Fuse.rescale a.c3 (by decide) he
    · exact Fuse.rescale a.c4 (by decide) he
    · exact Fuse.rescale a.c5 (by decide) he
    · exact Fuse.rescale a.c6 (by decide) he
    · exact Fuse.rescale a.c7 (by decide) he
    · exact Fuse.rescale a.c8 (by decide) he
    · exact Fuse.rescale a.c9 (by decide) he
    · exact Fuse.rescale a.c10 (by decide) he
    · exact Fuse.rescale a.c11 (by decide) he
    · exact Fuse.rescale a.c12 (by decide) he
    · exact Fuse.rescale a.c13 (by decide) he
    · exact Fuse.rescale a.c14 (by decide) he
    · exact Fuse.rescale a.c15 (by decide) he
    · exact Fuse.rescale a.c16 (by decide) he
    · exact Fuse.rescale a.c17 (by decide) he
    · exact Fuse.rescale a.c18 (by decide) he
    · exact Fuse.rescale a.c19 (by decide) he
    · exact Fuse.rescale a.c20 (by decide) he
    · exact Fuse.rescale a.c21 (by decide) he
    · exact Fuse.rescale a.c22 (by decide) he
    · exact Fuse.rescale a.c23 (by decide) he
    · exact Fuse.rescale a.c24 (by decide) he
    · exact Fuse.rescale a.c25 (by decide) he
    · exact Fuse.rescale a.c26 (by decide) he
    · exact Fuse.rescale a.c27 (by decide) he
    · exact Fuse.rescale a.c28 (by decide) he
    · exact Fuse.rescale a.c29 (by decide) he
    · exact Fuse.rescale a.c30 (by decide) he
    · exact Fuse.rescale a.c31 (by decide) he
    · exact Fuse.rescale a.c32 (by decide) he
    · exact Fuse.rescale a.c33 (by decide) he
    · exact Fuse.rescale a.c34 (by decide) he
    · exact Fuse.rescale a.c35 (by decide) he
    · exact Fuse.rescale a.c36 (by decide) he
    · exact Fuse.rescale a.c37 (by decide) he
    · exact Fuse.rescale a.c38 (by decide) he
    · exact Fuse.rescale a.c39 (by decide) he
    · exact Fuse.rescale a.c40 (by decide) he
    · exact Fuse.rescale a.c41 (by decide) he
    · exact Fuse.rescale a.c42 (by decide) he
    · exact Fuse.rescale a.c43 (by decide) he
    · exact Fuse.rescale a.c44 (by decide) he
    · exact Fuse.rescale a.c45 (by decide) he
    · exact Fuse.rescale a.c46 (by decide) he
    · exact Fuse.rescale a.c47 (by decide) he
    · exact Fuse.rescale a.c48 (by decide) he
    · exact Fuse.rescale a.c49 (by decide) he
    · exact Fuse.rescale a.c50 (by decide) he
    · exact Fuse.rescale a.c51 (by decide) he
    · exact Fuse.rescale a.c52 (by decide) he
    · exact Fuse.rescale a.c53 (by decide) he
    · exact Fuse.rescale a.c54 (by decide) he
    · exact Fuse.rescale a.c55 (by decide) he
    · exact Fuse.rescale a.c56 (by decide) he
    · exact Fuse.rescale a.c57 (by decide) he
    · exact Fuse.rescale a.c58 (by decide) he
    · exact Fuse.rescale a.c59 (by decide) he
    · exact Fuse.rescale a.c60 (by decide) he
    · exact Fuse.rescale a.c61 (by decide) he
    · exact Fuse.rescale a.c62 (by decide) he
    · exact Fuse.rescale a.c63 (by decide) he
    · exact Fuse.rescale a.c64 (by decide) he
    · exact Fuse.rescale a.c65 (by decide) he
    · exact Fuse.rescale a.c66 (by decide) he
    · exact Fuse.rescale a.c67 (by decide) he
    · exact Fuse.rescale a.c68 (by decide) he
    · exact Fuse.rescale a.c69 (by decide) he
    · exact Fuse.rescale a.c70 (by decide) he
    · exact Fuse.rescale a.c71 (by decide) he
    · exact Fuse.rescale a.c72 (by decide) he
    · exact Fuse.rescale a.c73 (by decide) he
    · exact Fuse.rescale a.c74 (by decide) he
    · exact Fuse.rescale a.c75 (by decide) he
    · exact Fuse.rescale a.c76 (by decide) he
    · exact Fuse.rescale a.c77 (by decide) he
    · exact Fuse.rescale a.c78 (by decide) he
    · exact Fuse.rescale a.c79 (by decide) he

#print axioms transfer_vector
#print axioms return_to_seed

end

end MIPStar.Connes.Twine
