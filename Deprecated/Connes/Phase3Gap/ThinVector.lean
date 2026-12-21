import Connes.BlockBias.SaberVector
import Deprecated.Connes.Phase3Gap.Chord

/-! The signed-word derivation with an explicit price for each cell.
Only the initial hypotheses and the numeric bounds have changed. -/
namespace MIPStar.Connes.Phase3Gap.ThinVector
open Square Crest BlockBias.Saber
open Fuse (Ledger digits metricBook)
noncomputable section

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem recover {G : Type} [Group G] (X : Fin 20 → G) (B : Ledger X) (j : G)
    (R : ℕ → G → G → Prop) (good : ∀ r p, B.defect false r p ↔ R r p 1)
    (odd : ∀ r p, B.defect true r p ↔ R r p j) (h : Full (R 1) X j) :
    Arch.Seed (R 18432) (restore X) j ∧
    Chord.Pair (R 1344) (restore X) j := by
  have v0 : B.Cell (digits [32,32,32,1]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 16) * ((X 16) * ((X 16) * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c7
  have v1 : B.Cell (digits [0,33,33,33]) false 1 := B.inv v0 rfl
  have v2 : B.Cell (digits [18,0,33,33,33,19]) false 3 := B.act (digits [18]) v1 rfl
  have v3 : B.Cell (digits [1,32,32,32]) false 3 := B.act (digits [1]) v0 rfl
  have v4 : B.Cell (digits [18,32,32,32,19,1,32,32,32,18,33,33,33,19]) false 13 := B.act
        (digits [18,32,32,32,19]) v3 rfl
  have v5 : B.Cell (digits [18,0,19,1,32,32,32,18,33,33,33,19]) false 16 := B.mul v2 v4 rfl
  have v6 : B.Cell (digits [18,32,19,33]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 9) * ((X 16) * ((X 9)⁻¹ * ((X 16)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c3
  have v7 : B.Cell (digits [32,18,32,19,33,33]) false 3 := B.act (digits [32]) v6 rfl
  have v8 : B.Cell (digits [18,32,32,19,33,33]) false 4 := B.mul v6 v7 rfl
  have v9 : B.Cell (digits [32,32,18,32,19,33,33,33]) false 5 := B.act (digits [32,32]) v6 rfl
  have v10 : B.Cell (digits [18,32,32,32,19,33,33,33]) false 9 := B.mul v8 v9 rfl
  have v11 : B.Cell (digits [18,0,19,1]) false 25 := B.mul v5 v10 rfl
  have v12 : B.Cell (digits [0,18,1,19]) false 25 := B.inv v11 rfl
  have v13 : B.Cell (digits [19,0,18,1]) false 27 := B.act (digits [19]) v12 rfl
  have v14 : B.Cell (digits [18,21,5,2,19,0,18,1,3,4,20,19]) false 35 := B.act (digits
        [18,21,5,2]) v13 rfl
  have v15 : B.Cell (digits [34,32,34,3]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 17) * ((X 16) * ((X 17) * ((X 1)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c9
  have v16 : B.Cell (digits [2,35,33,35]) false 1 := B.inv v15 rfl
  have v17 : B.Cell (digits [0,0,0,35]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 0) * ((X 0) * ((X 0) * ((X 17)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c8
  have v18 : B.Cell (digits [34,1,1,1]) false 1 := B.inv v17 rfl
  have v19 : B.Cell (digits [32,32,32,0,33,33,33,33,33,33]) false 7 := B.act (digits
        [32,32,32]) v1 rfl
  have v20 : B.Cell (digits [0,0,33,33,33,33,33,33]) false 8 := B.mul v1 v19 rfl
  have v21 : B.Cell (digits [32,32,32,32,32,32,0,33,33,33,33,33,33,33,33,33]) false 13 := B.act
        (digits [32,32,32,32,32,32]) v1 rfl
  have v22 : B.Cell (digits [0,0,0,33,33,33,33,33,33,33,33,33]) false 21 := B.mul v20 v21 rfl
  have v23 : B.Cell (digits [34,33,33,33,33,33,33,33,33,33]) false 22 := B.mul v18 v22 rfl
  have v24 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,34,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 42 := B.act (digits [32,32,32,32,32,32,32,32,32,32])
        v23 rfl
  have v25 : B.Cell (digits
        [34,32,34,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 64 := B.mul
        v23 v24 rfl
  have v26 : B.Cell (digits [2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false
        65 := B.mul v16 v25 rfl
  have v27 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33]) false 39 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v1 rfl
  have v28 : B.Cell (digits [2,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33]) false 104 := B.mul v26 v27 rfl
  have v29 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3]) false
        65 := B.inv v26 rfl
  have v30 : B.Cell (digits [3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false
        67 := B.act (digits [3]) v29 rfl
  have v31 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         3,33,33,33]) false 111 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v30 rfl
  have v32 : B.Cell (digits [2,0,3,33,33,33]) false 215 := B.mul v28 v31 rfl
  have v33 : B.Cell (digits [2,0,3,1]) false 216 := B.mul v32 v0 rfl
  have v34 : B.Cell (digits [21,5,2,0,3,1,4,20]) false 220 := B.act (digits [21,5]) v33 rfl
  have v35 : B.Cell (digits [16,16,3]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 8) * ((X 8) * ((X 1)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c18
  have v36 : B.Cell (digits [2,17,17]) false 1 := B.inv v35 rfl
  have v37 : B.Cell (digits [17,17,2]) false 5 := B.act (digits [17,17]) v36 rfl
  have v38 : B.Cell (digits [2,4,17,17,2,5,3]) false 9 := B.act (digits [2,4]) v37 rfl
  have v39 : B.Cell (digits [16,16,4,17,17,2,5,3]) false 10 := B.mul v35 v38 rfl
  have v40 : B.Cell (digits [2,4,3,16,16,5,17,17]) false 10 := B.inv v39 rfl
  have v41 : B.Cell (digits [16,4,17,14]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 8) * ((X 2) * ((X 8)⁻¹ * ((X 7) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c20
  have v42 : B.Cell (digits [16,16,4,17,14,17]) false 3 := B.act (digits [16]) v41 rfl
  have v43 : B.Cell (digits [2,4,3,16,14,17]) false 13 := B.mul v40 v42 rfl
  have v44 : B.Cell (digits [16,14,17,12]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 8) * ((X 7) * ((X 8)⁻¹ * ((X 6) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c16
  have v45 : B.Cell (digits [13,16,15,17]) false 1 := B.inv v44 rfl
  have v46 : B.Cell (digits [16,15,17,13]) false 7 := B.act (digits [16,15,17]) v45 rfl
  have v47 : B.Cell (digits [2,4,3,13]) false 20 := B.mul v43 v46 rfl
  have v48 : B.Cell (digits [12,2,0,3,1,13]) false 218 := B.act (digits [12]) v33 rfl
  have v49 : B.Cell (digits [2,4,0,3,1,13]) false 238 := B.mul v47 v48 rfl
  have v50 : B.Cell (digits [12,2,5,3]) false 20 := B.inv v47 rfl
  have v51 : B.Cell (digits [2,5,3,12]) false 26 := B.act (digits [2,5,3]) v50 rfl
  have v52 : B.Cell (digits [12,0,2,5,3,12,1,13]) false 30 := B.act (digits [12,0]) v51 rfl
  have v53 : B.Cell (digits [2,4,0,5,3,12,1,13]) false 268 := B.mul v49 v52 rfl
  have v54 : B.Cell (digits [0,2,1,3]) false 216 := B.inv v33 rfl
  have v55 : B.Cell (digits [2,1,3,0]) false 222 := B.act (digits [2,1,3]) v54 rfl
  have v56 : B.Cell (digits [12,0,13,2,1,3,0,12,1,13]) false 228 := B.act (digits [12,0,13])
        v55 rfl
  have v57 : B.Cell (digits [2,4,0,5,1,3,0,12,1,13]) false 496 := B.mul v53 v56 rfl
  have v58 : B.Cell (digits [12,0,13,1]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 6) * ((X 0) * ((X 6)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c17
  have v59 : B.Cell (digits [2,4,0,5,1,3]) false 497 := B.mul v57 v58 rfl
  have v60 : B.Cell (digits [4,0,5,1]) false 499 := B.act (digits [3]) v59 rfl
  have v61 : B.Cell (digits [0,4,1,5]) false 499 := B.inv v60 rfl
  have v62 : B.Cell (digits [5,0,4,1]) false 501 := B.act (digits [5]) v61 rfl
  have v63 : B.Cell (digits [21,5,0,4,1,20]) false 503 := B.act (digits [21]) v62 rfl
  have v64 : B.Cell (digits [21,5,2,0,3,4,1,20]) false 723 := B.mul v34 v63 rfl
  have v65 : B.Cell (digits [20,6,21,1]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 10) * ((X 3) * ((X 10)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c0
  have v66 : B.Cell (digits [0,20,7,21]) false 1 := B.inv v65 rfl
  have v67 : B.Cell (digits [21,0,20,7]) false 3 := B.act (digits [21]) v66 rfl
  have v68 : B.Cell (digits [21,5,2,0,3,4,20,7]) false 726 := B.mul v64 v67 rfl
  have v69 : B.Cell (digits [18,21,5,2,0,3,4,20,7,19]) false 728 := B.act (digits [18]) v68 rfl
  have v70 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,7,19]) false 763 := B.mul v14 v69 rfl
  have v71 : B.Cell (digits [18,6,19,7]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 9) * ((X 3) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c13
  have v72 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 764 := B.mul v70 v71 rfl
  have v73 : B.Cell (digits [6,18,7,19]) false 1 := B.inv v71 rfl
  have v74 : B.Cell (digits [19,6,18,7]) false 3 := B.act (digits [19]) v73 rfl
  have v75 : B.Cell (digits [18,21,5,2,19,6,18,7,3,4,20,19]) false 11 := B.act (digits
        [18,21,5,2]) v74 rfl
  have v76 : B.Cell (digits [2,6,17,17,2,7,3]) false 9 := B.act (digits [2,6]) v37 rfl
  have v77 : B.Cell (digits [16,16,6,17,17,2,7,3]) false 10 := B.mul v35 v76 rfl
  have v78 : B.Cell (digits [2,6,3,16,16,7,17,17]) false 10 := B.inv v77 rfl
  have v79 : B.Cell (digits [16,6,17,0]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 8) * ((X 3) * ((X 8)⁻¹ * ((X 0) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c5
  have v80 : B.Cell (digits [16,16,6,17,0,17]) false 3 := B.act (digits [16]) v79 rfl
  have v81 : B.Cell (digits [2,6,3,16,0,17]) false 13 := B.mul v78 v80 rfl
  have v82 : B.Cell (digits [2,0,17,17,2,1,3]) false 9 := B.act (digits [2,0]) v37 rfl
  have v83 : B.Cell (digits [16,16,0,17,17,2,1,3]) false 10 := B.mul v35 v82 rfl
  have v84 : B.Cell (digits [16,16,0,17,17,1]) false 226 := B.mul v83 v33 rfl
  have v85 : B.Cell (digits [1,16,7,17]) false 1 := B.inv v79 rfl
  have v86 : B.Cell (digits [16,7,17,1]) false 7 := B.act (digits [16,7,17]) v85 rfl
  have v87 : B.Cell (digits [0,16,6,17]) false 7 := B.inv v86 rfl
  have v88 : B.Cell (digits [16,16,0,17,6,17]) false 233 := B.mul v84 v87 rfl
  have v89 : B.Cell (digits [16,0,17,6]) false 235 := B.act (digits [17]) v88 rfl
  have v90 : B.Cell (digits [7,16,1,17]) false 235 := B.inv v89 rfl
  have v91 : B.Cell (digits [16,1,17,7]) false 241 := B.act (digits [16,1,17]) v90 rfl
  have v92 : B.Cell (digits [2,6,3,7]) false 254 := B.mul v81 v91 rfl
  have v93 : B.Cell (digits [21,5,2,6,3,7,4,20]) false 258 := B.act (digits [21,5]) v92 rfl
  have v94 : B.Cell (digits [15,16,6,17,0,14]) false 3 := B.act (digits [15]) v79 rfl
  have v95 : B.Cell (digits [16,4,6,17,0,14]) false 4 := B.mul v41 v94 rfl
  have v96 : B.Cell (digits [15,16,5,17]) false 1 := B.inv v41 rfl
  have v97 : B.Cell (digits [16,5,17,15]) false 7 := B.act (digits [16,5,17]) v96 rfl
  have v98 : B.Cell (digits [15,1,16,5,17,15,0,14]) false 11 := B.act (digits [15,1]) v97 rfl
  have v99 : B.Cell (digits [16,4,6,5,17,15,0,14]) false 15 := B.mul v95 v98 rfl
  have v100 : B.Cell (digits [15,1,14,16,7,17,1,15,0,14]) false 13 := B.act (digits [15,1,14])
        v86 rfl
  have v101 : B.Cell (digits [16,4,6,5,7,17,1,15,0,14]) false 28 := B.mul v99 v100 rfl
  have v102 : B.Cell (digits [4,12,5,39]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 19)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c19
  have v103 : B.Cell (digits [12,14,13,15]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c21
  have v104 : B.Cell (digits [14,12,15,13]) false 1 := B.inv v103 rfl
  have v105 : B.Cell (digits [12,14,39]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c30
  have v106 : B.Cell (digits [14,12,39]) false 2 := B.mul v104 v105 rfl
  have v107 : B.Cell (digits [38,13,15]) false 2 := B.inv v106 rfl
  have v108 : B.Cell (digits [4,12,5,13,15]) false 3 := B.mul v102 v107 rfl
  have v109 : B.Cell (digits [14,12,4,13,5]) false 3 := B.inv v108 rfl
  have v110 : B.Cell (digits [12,4,13,5,14]) false 11 := B.act (digits [12,4,13,5]) v109 rfl
  have v111 : B.Cell (digits [14,0,12,4,13,5,14,1,15]) false 15 := B.act (digits [14,0]) v110 rfl
  have v112 : B.Cell (digits [4,12,5,13,0,12,4,13,5,14,1,15]) false 18 := B.mul v108 v111 rfl
  have v113 : B.Cell (digits [14,0,15,4,12,5,13,1,12,4,13,5]) false 18 := B.inv v112 rfl
  have v114 : B.Cell (digits [0,12,1,13]) false 1 := B.inv v58 rfl
  have v115 : B.Cell (digits [4,0,12,1,13,5]) false 3 := B.act (digits [4]) v114 rfl
  have v116 : B.Cell (digits [0,4,12,1,13,5]) false 502 := B.mul v61 v115 rfl
  have v117 : B.Cell (digits [0,5,1,4]) false 505 := B.act (digits [0,5,1]) v60 rfl
  have v118 : B.Cell (digits [4,12,0,5,1,4,13,5]) false 509 := B.act (digits [4,12]) v117 rfl
  have v119 : B.Cell (digits [0,4,12,5,1,4,13,5]) false 1011 := B.mul v116 v118 rfl
  have v120 : B.Cell (digits [0,13,1,12]) false 7 := B.act (digits [0,13,1]) v58 rfl
  have v121 : B.Cell (digits [4,12,5,0,13,1,12,4,13,5]) false 13 := B.act (digits [4,12,5])
        v120 rfl
  have v122 : B.Cell (digits [0,4,12,5,13,1,12,4,13,5]) false 1024 := B.mul v119 v121 rfl
  have v123 : B.Cell (digits [4,12,5,13,0,12,4,13,5,1]) false 1024 := B.inv v122 rfl
  have v124 : B.Cell (digits [14,0,15,1]) false 1042 := B.mul v113 v123 rfl
  have v125 : B.Cell (digits [15,1,14,0]) false 1046 := B.act (digits [1,15]) v124 rfl
  have v126 : B.Cell (digits [16,4,6,5,7,17]) false 1074 := B.mul v101 v125 rfl
  have v127 : B.Cell (digits [4,6,5,7]) false 1076 := B.act (digits [17]) v126 rfl
  have v128 : B.Cell (digits [6,4,7,5]) false 1076 := B.inv v127 rfl
  have v129 : B.Cell (digits [5,6,4,7]) false 1078 := B.act (digits [5]) v128 rfl
  have v130 : B.Cell (digits [21,5,6,4,7,20]) false 1080 := B.act (digits [21]) v129 rfl
  have v131 : B.Cell (digits [21,5,2,6,3,4,7,20]) false 1338 := B.mul v93 v130 rfl
  have v132 : B.Cell (digits [20,8,21,7]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 10) * ((X 4) * ((X 10)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c1
  have v133 : B.Cell (digits [6,20,9,21]) false 1 := B.inv v132 rfl
  have v134 : B.Cell (digits [21,6,20,9]) false 3 := B.act (digits [21]) v133 rfl
  have v135 : B.Cell (digits [21,5,2,6,3,4,20,9]) false 1341 := B.mul v131 v134 rfl
  have v136 : B.Cell (digits [18,21,5,2,6,3,4,20,9,19]) false 1343 := B.act (digits [18]) v135 rfl
  have v137 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,9,19]) false 1354 := B.mul v75 v136 rfl
  have v138 : B.Cell (digits [18,8,19,9]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 9) * ((X 4) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c14
  have v139 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 1355 := B.mul v137 v138 rfl
  have v140 : B.Cell (digits []) false 0 := B.refl rfl
  have v141 : B.Cell (digits
        [18,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19]) false 67 := B.act
        (digits [18]) v26 rfl
  have v142 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,3,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 109 := B.act (digits
        [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19]) v30 rfl
  have v143 : B.Cell (digits
        [18,2,19,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 176 := B.mul v141 v142 rfl
  have v144 : B.Cell (digits [32,32,32,18,32,19,33,33,33,33]) false 7 := B.act (digits
        [32,32,32]) v6 rfl
  have v145 : B.Cell (digits [18,32,32,32,32,19,33,33,33,33]) false 16 := B.mul v10 v144 rfl
  have v146 : B.Cell (digits [32,32,32,32,18,32,19,33,33,33,33,33]) false 9 := B.act (digits
        [32,32,32,32]) v6 rfl
  have v147 : B.Cell (digits [18,32,32,32,32,32,19,33,33,33,33,33]) false 25 := B.mul v145
        v146 rfl
  have v148 : B.Cell (digits [32,32,32,32,32,18,32,19,33,33,33,33,33,33]) false 11 := B.act
        (digits [32,32,32,32,32]) v6 rfl
  have v149 : B.Cell (digits [18,32,32,32,32,32,32,19,33,33,33,33,33,33]) false 36 := B.mul
        v147 v148 rfl
  have v150 : B.Cell (digits [32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33]) false 13 :=
        B.act (digits [32,32,32,32,32,32]) v6 rfl
  have v151 : B.Cell (digits [18,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33]) false 49 :=
        B.mul v149 v150 rfl
  have v152 : B.Cell (digits [32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33]) false 15
        := B.act (digits [32,32,32,32,32,32,32]) v6 rfl
  have v153 : B.Cell (digits [18,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33]) false 64
        := B.mul v151 v152 rfl
  have v154 : B.Cell (digits [32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33])
        false 17 := B.act (digits [32,32,32,32,32,32,32,32]) v6 rfl
  have v155 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33])
        false 81 := B.mul v153 v154 rfl
  have v156 : B.Cell (digits
        [32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,33]) false 19 := B.act
        (digits [32,32,32,32,32,32,32,32,32]) v6 rfl
  have v157 : B.Cell (digits
        [18,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,33]) false 100 := B.mul
        v155 v156 rfl
  have v158 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 21 := B.act (digits [32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v159 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 121 := B.mul v157 v158 rfl
  have v160 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 23 := B.act (digits [32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v161 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 144 := B.mul v159 v160 rfl
  have v162 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 25 := B.act (digits [32,32,32,32,32,32,32,32,32,32,32,32])
        v6 rfl
  have v163 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 169 := B.mul v161 v162 rfl
  have v164 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 27 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v165 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 196 := B.mul v163 v164 rfl
  have v166 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 29 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v167 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 225 := B.mul v165 v166 rfl
  have v168 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 31 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v169 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 256 := B.mul v167 v168 rfl
  have v170 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 33 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v171 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 289 := B.mul v169 v170 rfl
  have v172 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 35 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v173 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 324 := B.mul v171 v172 rfl
  have v174 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 37 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v175 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 361 := B.mul v173 v174
        rfl
  have v176 : B.Cell (digits [18,2,19,3]) false 537 := B.mul v143 v175 rfl
  have v177 : B.Cell (digits [18,1,19,0]) false 31 := B.act (digits [18,1,19]) v12 rfl
  have v178 : B.Cell (digits [2,18,1,19,0,3]) false 33 := B.act (digits [2]) v177 rfl
  have v179 : B.Cell (digits [18,2,1,19,0,3]) false 570 := B.mul v176 v178 rfl
  have v180 : B.Cell (digits [2,1,18,1,19,0,0,3]) false 35 := B.act (digits [2,1]) v177 rfl
  have v181 : B.Cell (digits [18,2,1,1,19,0,0,3]) false 605 := B.mul v179 v180 rfl
  have v182 : B.Cell (digits [2,1,1,18,1,19,0,0,0,3]) false 37 := B.act (digits [2,1,1]) v177 rfl
  have v183 : B.Cell (digits [18,2,1,1,1,19,0,0,0,3]) false 642 := B.mul v181 v182 rfl
  have v184 : B.Cell (digits [2,1,1,1,18,1,19,0,0,0,0,3]) false 39 := B.act (digits [2,1,1,1])
        v177 rfl
  have v185 : B.Cell (digits [18,2,1,1,1,1,19,0,0,0,0,3]) false 681 := B.mul v183 v184 rfl
  have v186 : B.Cell (digits [2,1,1,1,1,18,1,19,0,0,0,0,0,3]) false 41 := B.act (digits
        [2,1,1,1,1]) v177 rfl
  have v187 : B.Cell (digits [18,2,1,1,1,1,1,19,0,0,0,0,0,3]) false 722 := B.mul v185 v186 rfl
  have v188 : B.Cell (digits [2,1,1,1,1,1,18,1,19,0,0,0,0,0,0,3]) false 43 := B.act (digits
        [2,1,1,1,1,1]) v177 rfl
  have v189 : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 765 := B.mul v187 v188 rfl
  have v190 : B.Cell (digits [2,1,1,1,1,1,1,18,0,0,0,0,0,0,3,19]) false 765 := B.inv v189 rfl
  have v191 : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 767 := B.act (digits
        [19]) v190 rfl
  have v192 : B.Cell (digits [2,8,3,11]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c4
  have v193 : B.Cell (digits [1,2,1,3,0,0]) false 224 := B.act (digits [1]) v55 rfl
  have v194 : B.Cell (digits [2,1,1,3,0,0]) false 446 := B.mul v55 v193 rfl
  have v195 : B.Cell (digits [1,1,2,1,3,0,0,0]) false 226 := B.act (digits [1,1]) v55 rfl
  have v196 : B.Cell (digits [2,1,1,1,3,0,0,0]) false 672 := B.mul v194 v195 rfl
  have v197 : B.Cell (digits [1,1,1,2,1,3,0,0,0,0]) false 228 := B.act (digits [1,1,1]) v55 rfl
  have v198 : B.Cell (digits [2,1,1,1,1,3,0,0,0,0]) false 900 := B.mul v196 v197 rfl
  have v199 : B.Cell (digits [1,1,1,1,2,1,3,0,0,0,0,0]) false 230 := B.act (digits [1,1,1,1])
        v55 rfl
  have v200 : B.Cell (digits [2,1,1,1,1,1,3,0,0,0,0,0]) false 1130 := B.mul v198 v199 rfl
  have v201 : B.Cell (digits [1,1,1,1,1,2,1,3,0,0,0,0,0,0]) false 232 := B.act (digits
        [1,1,1,1,1]) v55 rfl
  have v202 : B.Cell (digits [2,1,1,1,1,1,1,3,0,0,0,0,0,0]) false 1362 := B.mul v200 v201 rfl
  have v203 : B.Cell (digits [1,1,1,1,1,1,2,0,0,0,0,0,0,3]) false 1362 := B.inv v202 rfl
  have v204 : B.Cell (digits [2,1,1,1,1,1,1,2,0,0,0,0,0,0,3,3]) false 1364 := B.act (digits
        [2]) v203 rfl
  have v205 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,3,0,0,0,0,0,0]) false 1374
        := B.act (digits [1,1,1,1,1,1]) v203 rfl
  have v206 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3]) false 2736
        := B.mul v205 v203 rfl
  have v207 : B.Cell (digits [2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 2740 := B.act (digits [2,2]) v206 rfl
  have v208 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 4104 := B.mul v204 v207 rfl
  have v209 : B.Cell (digits [2,2,2]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 1) * ((X 1) * ((X 1) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c10
  have v210 : B.Cell (digits [32,32,32,32,32,32,0,0,33,33,33,33,33,33,33,33,33,33,33,33]) false
        20 := B.act (digits [32,32,32,32,32,32]) v20 rfl
  have v211 : B.Cell (digits [0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33]) false 28 := B.mul
        v20 v210 rfl
  have v212 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,0,0,0,0,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 52 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32]) v211 rfl
  have v213 : B.Cell (digits
        [0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33]) false 80 := B.mul v211 v212 rfl
  have v214 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 49 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32]) v1 rfl
  have v215 : B.Cell (digits [0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33]) false 129 := B.mul v213 v214 rfl
  have v216 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 183 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32]) v215 rfl
  have v217 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 312 := B.mul v215 v216 rfl
  have v218 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33]) false 109 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32]) v1 rfl
  have v219 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 421 := B.mul v217 v218 rfl
  have v220 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,2,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 103 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v26 rfl
  have v221 : B.Cell (digits
        [2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 168 := B.mul v26 v220 rfl
  have v222 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,2,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 141 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v26 rfl
  have v223 : B.Cell (digits [2,2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 309 := B.mul v221 v222
        rfl
  have v224 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3,3,3]) false 309 := B.inv v223 rfl
  have v225 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 310 := B.mul v224 v209 rfl
  have v226 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) false 731 := B.mul v219
        v225 rfl
  have v227 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 731 := B.inv v226 rfl
  have v228 : B.Cell (digits [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 732 := B.mul
        v209 v227 rfl
  have v229 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 4836 :=
        B.mul v208 v228 rfl
  have v230 : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 1374 := B.act (digits
        [0,0,0,0,0,0]) v202 rfl
  have v231 : B.Cell (digits [4,8,5,9]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c22
  have v232 : B.Cell (digits [5,10,4,27]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 2)⁻¹ * ((X 5) * ((X 2) * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c26
  have v233 : B.Cell (digits [26,5,11,4]) false 1 := B.inv v232 rfl
  have v234 : B.Cell (digits [4,26,5,11]) false 3 := B.act (digits [4]) v233 rfl
  have v235 : B.Cell (digits [8,4,26,5,11,9]) false 5 := B.act (digits [8]) v234 rfl
  have v236 : B.Cell (digits [4,8,26,5,11,9]) false 6 := B.mul v231 v235 rfl
  have v237 : B.Cell (digits [8,4,9,5]) false 1 := B.inv v231 rfl
  have v238 : B.Cell (digits [4,9,5,8]) false 7 := B.act (digits [4,9,5]) v237 rfl
  have v239 : B.Cell (digits [8,10,4,9,5,8,11,9]) false 11 := B.act (digits [8,10]) v238 rfl
  have v240 : B.Cell (digits [4,8,26,9,5,8,11,9]) false 17 := B.mul v236 v239 rfl
  have v241 : B.Cell (digits [10,4,27,5]) false 3 := B.inv v234 rfl
  have v242 : B.Cell (digits [4,27,5,10]) false 9 := B.act (digits [4,27,5]) v241 rfl
  have v243 : B.Cell (digits [8,10,9,4,27,5,10,8,11,9]) false 15 := B.act (digits [8,10,9])
        v242 rfl
  have v244 : B.Cell (digits [4,8,26,9,27,5,10,8,11,9]) false 32 := B.mul v240 v243 rfl
  have v245 : B.Cell (digits [8,10,9,11,4,26,8,27,9,5]) false 32 := B.inv v244 rfl
  have v246 : B.Cell (digits [8,26,9,27]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 4) * ((X 13) * ((X 4)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c6
  have v247 : B.Cell (digits [4,8,26,9,27,5]) false 3 := B.act (digits [4]) v246 rfl
  have v248 : B.Cell (digits [8,10,9,11]) false 35 := B.mul v245 v247 rfl
  have v249 : B.Cell (digits [21,5,2,8,3,11,4,20]) false 5 := B.act (digits [21,5]) v192 rfl
  have v250 : B.Cell (digits [21,5,10,4,27,20]) false 3 := B.act (digits [21]) v232 rfl
  have v251 : B.Cell (digits [21,5,2,8,3,4,27,20]) false 8 := B.mul v249 v250 rfl
  have v252 : B.Cell (digits [20,0,21,27]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 10) * ((X 0) * ((X 10)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c2
  have v253 : B.Cell (digits [26,20,1,21]) false 1 := B.inv v252 rfl
  have v254 : B.Cell (digits [21,26,20,1]) false 3 := B.act (digits [21]) v253 rfl
  have v255 : B.Cell (digits [21,5,2,8,3,4,20,1]) false 11 := B.mul v251 v254 rfl
  have v256 : B.Cell (digits [0,21,5,2,0,3,4,20,7,1]) false 728 := B.act (digits [0]) v68 rfl
  have v257 : B.Cell (digits [21,5,2,8,0,3,4,20,7,1]) false 739 := B.mul v255 v256 rfl
  have v258 : B.Cell (digits [0,21,5,2,9,3,4,20]) false 11 := B.inv v255 rfl
  have v259 : B.Cell (digits [21,5,2,9,3,4,20,0]) false 25 := B.act (digits [21,5,2,9,3,4,20])
        v258 rfl
  have v260 : B.Cell (digits [0,6,21,5,2,9,3,4,20,0,7,1]) false 29 := B.act (digits [0,6])
        v259 rfl
  have v261 : B.Cell (digits [21,5,2,8,0,9,3,4,20,0,7,1]) false 768 := B.mul v257 v260 rfl
  have v262 : B.Cell (digits [6,21,5,2,1,3,4,20]) false 726 := B.inv v68 rfl
  have v263 : B.Cell (digits [21,5,2,1,3,4,20,6]) false 740 := B.act (digits
        [21,5,2,1,3,4,20]) v262 rfl
  have v264 : B.Cell (digits [0,6,1,21,5,2,1,3,4,20,6,0,7,1]) false 746 := B.act (digits
        [0,6,1]) v263 rfl
  have v265 : B.Cell (digits [21,5,2,8,0,9,1,3,4,20,6,0,7,1]) false 1514 := B.mul v261 v264 rfl
  have v266 : B.Cell (digits [0,6,1,7,21,5,2,0,8,1,9,3,4,20]) false 1514 := B.inv v265 rfl
  have v267 : B.Cell (digits [0,8,1,37]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 0) * ((X 4) * ((X 0)⁻¹ * ((X 18)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c11
  have v268 : B.Cell (digits [23,8,37]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 11)⁻¹ * ((X 4) * ((X 18)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c29
  have v269 : B.Cell (digits [36,9,22]) false 1 := B.inv v268 rfl
  have v270 : B.Cell (digits [0,8,1,9,22]) false 2 := B.mul v267 v269 rfl
  have v271 : B.Cell (digits [23,8,0,9,1]) false 2 := B.inv v270 rfl
  have v272 : B.Cell (digits [8,0,9,1,23]) false 10 := B.act (digits [8,0,9,1]) v271 rfl
  have v273 : B.Cell (digits [21,5,2,8,0,9,1,23,3,4,20]) false 16 := B.act (digits [21,5,2])
        v272 rfl
  have v274 : B.Cell (digits [0,6,1,7,21,5,2,23,3,4,20]) false 1530 := B.mul v266 v273 rfl
  have v275 : B.Cell (digits [21,5,2,22,3,4,20,0,21,5,2,9,23,3,4,20]) false 25 := B.act
        (digits [21,5,2,22,3,4,20]) v258 rfl
  have v276 : B.Cell (digits [0,6,1,7,0,21,5,2,9,23,3,4,20]) false 1555 := B.mul v274 v275 rfl
  have v277 : B.Cell (digits [21,5,2,22,3,4,20,6,0,7,1]) false 1530 := B.inv v274 rfl
  have v278 : B.Cell (digits [6,0,7,1,21,5,2,22,3,4,20]) false 1538 := B.act (digits [6,0,7,1])
        v277 rfl
  have v279 : B.Cell (digits [21,5,2,22,8,3,4,20,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 1554 :=
        B.act (digits [21,5,2,22,8,3,4,20]) v278 rfl
  have v280 : B.Cell (digits [0,6,1,7,0,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 3109 := B.mul
        v276 v279 rfl
  have v281 : B.Cell (digits [1,21,5,2,8,3,4,20]) false 13 := B.act (digits [1]) v255 rfl
  have v282 : B.Cell (digits [21,5,2,22,8,23,3,4,20,1,21,5,2,8,22,9,23,3,4,20]) false 31 :=
        B.act (digits [21,5,2,22,8,23,3,4,20]) v281 rfl
  have v283 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1,21,5,2,8,22,9,23,3,4,20]) false 3140 :=
        B.mul v280 v282 rfl
  have v284 : B.Cell (digits [23,8,22,9]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 11)⁻¹ * ((X 4) * ((X 11) * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c12
  have v285 : B.Cell (digits [8,23,9,22]) false 1 := B.inv v284 rfl
  have v286 : B.Cell (digits [22,8,23,9]) false 3 := B.act (digits [22]) v285 rfl
  have v287 : B.Cell (digits [21,5,2,22,8,23,9,3,4,20]) false 9 := B.act (digits [21,5,2])
        v286 rfl
  have v288 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1]) false 3149 := B.mul v283 v287 rfl
  have v289 : B.Cell (digits [0,0,6,1,7,1,6,0,7,1]) false 3149 := B.inv v288 rfl
  have v290 : B.Cell (digits [6,0,7,0,6,1,7,1]) false 3157 := B.act (digits [6,0,7,1]) v289 rfl
  have v291 : B.Cell (digits [21,5,2,22,3,4,20,6,21,5,2,1,23,3,4,20]) false 740 := B.act
        (digits [21,5,2,22,3,4,20]) v262 rfl
  have v292 : B.Cell (digits [0,6,1,21,5,2,1,23,3,4,20]) false 2270 := B.mul v274 v291 rfl
  have v293 : B.Cell (digits [21,5,2,22,0,3,4,20,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 1554 :=
        B.act (digits [21,5,2,22,0,3,4,20]) v278 rfl
  have v294 : B.Cell (digits [0,6,1,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 3824 := B.mul v292
        v293 rfl
  have v295 : B.Cell (digits [7,21,5,2,0,3,4,20]) false 728 := B.act (digits [7]) v68 rfl
  have v296 : B.Cell (digits [21,5,2,22,0,23,3,4,20,7,21,5,2,0,22,1,23,3,4,20]) false 746 :=
        B.act (digits [21,5,2,22,0,23,3,4,20]) v295 rfl
  have v297 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,22,1,23,3,4,20]) false 4570 := B.mul
        v294 v296 rfl
  have v298 : B.Cell (digits [23,0,8,0,9,1,23,1,22]) false 14 := B.act (digits [23,0]) v272 rfl
  have v299 : B.Cell (digits [0,8,1,9,0,8,0,9,1,23,1,22]) false 16 := B.mul v270 v298 rfl
  have v300 : B.Cell (digits [23,0,22,0,8,1,9,1,8,0,9,1]) false 16 := B.inv v299 rfl
  have v301 : B.Cell (digits [3,4,20,6,21,1,5,2]) false 5 := B.act (digits [3,4]) v65 rfl
  have v302 : B.Cell (digits [3,4,0,5,1,2]) false 501 := B.act (digits [3]) v60 rfl
  have v303 : B.Cell (digits [3,4,20,6,21,5,1,2]) false 506 := B.mul v301 v302 rfl
  have v304 : B.Cell (digits [0,3,1,2]) false 218 := B.act (digits [3]) v33 rfl
  have v305 : B.Cell (digits [3,0,2,1]) false 218 := B.inv v304 rfl
  have v306 : B.Cell (digits [3,4,20,6,21,5,2,1]) false 724 := B.mul v303 v305 rfl
  have v307 : B.Cell (digits [0,3,4,20,7,21,5,2]) false 724 := B.inv v306 rfl
  have v308 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,7,17,21,5,2]) false 738 := B.act
        (digits [3,4,20,16,21,5,2]) v307 rfl
  have v309 : B.Cell (digits [3,4,20,16,6,17,0,21,5,2]) false 7 := B.act (digits [3,4,20]) v79 rfl
  have v310 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,0,21,5,2]) false 745 := B.mul v308
        v309 rfl
  have v311 : B.Cell (digits [3,4,20,0,21,27,5,2]) false 5 := B.act (digits [3,4]) v252 rfl
  have v312 : B.Cell (digits [3,4,26,5,11,2]) false 5 := B.act (digits [3,4]) v233 rfl
  have v313 : B.Cell (digits [3,4,20,0,21,5,11,2]) false 10 := B.mul v311 v312 rfl
  have v314 : B.Cell (digits [10,2,9,3]) false 1 := B.inv v192 rfl
  have v315 : B.Cell (digits [3,10,2,9]) false 3 := B.act (digits [3]) v314 rfl
  have v316 : B.Cell (digits [3,4,20,0,21,5,2,9]) false 13 := B.mul v313 v315 rfl
  have v317 : B.Cell (digits [8,3,4,20,1,21,5,2]) false 13 := B.inv v316 rfl
  have v318 : B.Cell (digits [3,4,20,1,21,5,2,8]) false 27 := B.act (digits [3,4,20,1,21,5,2])
        v317 rfl
  have v319 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,21,5,2,8]) false 772 := B.mul v310
        v318 rfl
  have v320 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,1,17,21,5,2]) false 27 := B.act
        (digits [3,4,20,16,21,5,2]) v317 rfl
  have v321 : B.Cell (digits [3,4,20,16,0,17,6,21,5,2]) false 241 := B.act (digits [3,4,20])
        v89 rfl
  have v322 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,6,21,5,2]) false 268 := B.mul v320
        v321 rfl
  have v323 : B.Cell (digits [3,4,20,7,21,5,2,0]) false 738 := B.act (digits
        [3,4,20,7,21,5,2]) v307 rfl
  have v324 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,0]) false 1006 := B.mul v322
        v323 rfl
  have v325 : B.Cell (digits [9,3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,0,8]) false 1008 := B.act
        (digits [9]) v324 rfl
  have v326 : B.Cell (digits [3,4,20,16,21,5,2,0,8,3,4,20,17,21,5,2,0,8]) false 1780 := B.mul
        v319 v325 rfl
  have v327 : B.Cell (digits [9,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) false 772 := B.inv v319 rfl
  have v328 : B.Cell (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,9]) false 802 := B.act
        (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) v327 rfl
  have v329 : B.Cell (digits [9,1,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,9,0,8]) false 806 :=
        B.act (digits [9,1]) v328 rfl
  have v330 : B.Cell (digits [3,4,20,16,21,5,2,0,8,1,3,4,20,17,21,5,2,9,0,8]) false 2586 :=
        B.mul v326 v329 rfl
  have v331 : B.Cell (digits [1,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) false 1006 := B.inv v324 rfl
  have v332 : B.Cell (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,1]) false 1036 := B.act
        (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) v331 rfl
  have v333 : B.Cell (digits [9,1,8,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,1,9,0,8]) false 1042 :=
        B.act (digits [9,1,8]) v332 rfl
  have v334 : B.Cell (digits [3,4,20,16,21,5,2,0,8,1,9,3,4,20,17,21,5,2,1,9,0,8]) false 3628
        := B.mul v330 v333 rfl
  have v335 : B.Cell (digits [9,1,8,0,3,4,20,16,21,5,2,8,0,9,1,3,4,20,17,21,5,2]) false 3628
        := B.inv v334 rfl
  have v336 : B.Cell (digits [3,4,20,16,21,5,2,8,0,9,1,3,4,20,17,21,5,2,9,1,8,0]) false 3664
        := B.act (digits [3,4,20,16,21,5,2,8,0,9,1,3,4,20,17,21,5,2]) v335 rfl
  have v337 : B.Cell (digits [9,1,8,3,4,20,16,21,5,2,8,0,9,1,3,4,20,17,21,5,2,9,1,8,0,9,0,8])
        false 3670 := B.act (digits [9,1,8]) v336 rfl
  have v338 : B.Cell (digits [3,4,20,16,21,5,2,0,8,1,8,0,9,1,3,4,20,17,21,5,2,9,1,8,0,9,0,8])
        false 6256 := B.mul v330 v337 rfl
  have v339 : B.Cell (digits
        [9,1,8,1,9,0,8,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,1,9,1,8,0,9,0,8]) false 1050 :=
        B.act (digits [9,1,8,1,9,0,8]) v332 rfl
  have v340 : B.Cell (digits
        [3,4,20,16,21,5,2,0,8,1,8,0,9,1,9,3,4,20,17,21,5,2,1,9,1,8,0,9,0,8]) false 7306 :=
        B.mul v338 v339 rfl
  have v341 : B.Cell (digits
        [9,1,8,1,9,0,8,0,3,4,20,16,21,5,2,8,0,8,1,9,0,9,1,3,4,20,17,21,5,2]) false 7306 :=
        B.inv v340 rfl
  have v342 : B.Cell (digits [23,8,8,0,9,1,23,9,22]) false 14 := B.act (digits [23,8]) v272 rfl
  have v343 : B.Cell (digits [0,8,1,8,0,9,1,23,9,22]) false 16 := B.mul v270 v342 rfl
  have v344 : B.Cell (digits [0,8,1,8,0,9,1,9]) false 17 := B.mul v343 v284 rfl
  have v345 : B.Cell (digits [3,4,20,16,21,5,2,0,8,1,8,0,9,1,9,3,4,20,17,21,5,2]) false 31 :=
        B.act (digits [3,4,20,16,21,5,2]) v344 rfl
  have v346 : B.Cell (digits [9,1,8,1,9,0,8,0]) false 7337 := B.mul v341 v345 rfl
  have v347 : B.Cell (digits [1,9,1,8,0,9,0,8]) false 7337 := B.inv v346 rfl
  have v348 : B.Cell (digits [8,0,9,0,8,1,9,1]) false 7343 := B.act (digits [0,8,0]) v347 rfl
  have v349 : B.Cell (digits [0,8,0,9,1,8,1,9]) false 7343 := B.inv v348 rfl
  have v350 : B.Cell (digits [0,8,1,9,0,8,0,9,1,1]) false 7351 := B.act (digits [0,8,1,9])
        v349 rfl
  have v351 : B.Cell (digits [23,0,22,1]) false 7367 := B.mul v300 v350 rfl
  have v352 : B.Cell (digits [0,23,1,22]) false 7367 := B.inv v351 rfl
  have v353 : B.Cell (digits [22,0,23,1]) false 7369 := B.act (digits [22]) v352 rfl
  have v354 : B.Cell (digits [21,5,2,22,0,23,1,3,4,20]) false 7375 := B.act (digits [21,5,2])
        v353 rfl
  have v355 : B.Cell (digits [0,6,1,6,0,7,1,7]) false 11945 := B.mul v297 v354 rfl
  have v356 : B.Cell (digits [15,16,14,17,12,14]) false 3 := B.act (digits [15]) v44 rfl
  have v357 : B.Cell (digits [16,4,14,17,12,14]) false 4 := B.mul v41 v356 rfl
  have v358 : B.Cell (digits [15,13,16,5,17,15,12,14]) false 11 := B.act (digits [15,13]) v97 rfl
  have v359 : B.Cell (digits [16,4,14,5,17,15,12,14]) false 15 := B.mul v357 v358 rfl
  have v360 : B.Cell (digits [15,13,14,16,15,17,13,15,12,14]) false 13 := B.act (digits
        [15,13,14]) v46 rfl
  have v361 : B.Cell (digits [16,4,14,5,15,17,13,15,12,14]) false 28 := B.mul v359 v360 rfl
  have v362 : B.Cell (digits [15,13,14,12]) false 5 := B.act (digits [15,13]) v104 rfl
  have v363 : B.Cell (digits [16,4,14,5,15,17]) false 33 := B.mul v361 v362 rfl
  have v364 : B.Cell (digits [4,14,5,15]) false 35 := B.act (digits [17]) v363 rfl
  have v365 : B.Cell (digits [15,4,14,5]) false 37 := B.act (digits [15]) v364 rfl
  have v366 : B.Cell (digits [16,12,2,5,3,17]) false 22 := B.act (digits [16]) v50 rfl
  have v367 : B.Cell (digits [16,2,17,17,17]) false 3 := B.act (digits [16]) v36 rfl
  have v368 : B.Cell (digits [16,2,17,3]) false 4 := B.mul v367 v35 rfl
  have v369 : B.Cell (digits [2,16,3,17]) false 4 := B.inv v368 rfl
  have v370 : B.Cell (digits [3,17,2,16]) false 8 := B.act (digits [3,17]) v369 rfl
  have v371 : B.Cell (digits [2,16,4,3,17,2,16,5,17,3]) false 14 := B.act (digits [2,16,4])
        v370 rfl
  have v372 : B.Cell (digits [16,2,4,3,17,2,16,5,17,3]) false 18 := B.mul v368 v371 rfl
  have v373 : B.Cell (digits [16,12,17,2,16,5,17,3]) false 40 := B.mul v366 v372 rfl
  have v374 : B.Cell (digits [2,16,4,17,14,3]) false 3 := B.act (digits [2]) v41 rfl
  have v375 : B.Cell (digits [16,12,17,2,14,3]) false 43 := B.mul v373 v374 rfl
  have v376 : B.Cell (digits [15,16,12,17,2,14,3,14]) false 45 := B.act (digits [15]) v375 rfl
  have v377 : B.Cell (digits [16,4,12,17,2,14,3,14]) false 46 := B.mul v41 v376 rfl
  have v378 : B.Cell (digits [15,2,15,3,16,5,17,15,2,14,3,14]) false 15 := B.act (digits
        [15,2,15,3]) v97 rfl
  have v379 : B.Cell (digits [16,4,12,5,17,15,2,14,3,14]) false 61 := B.mul v377 v378 rfl
  have v380 : B.Cell (digits [2,15,3,16,13,17]) false 43 := B.inv v375 rfl
  have v381 : B.Cell (digits [16,13,17,2,15,3]) false 49 := B.act (digits [16,13,17]) v380 rfl
  have v382 : B.Cell (digits [15,2,15,3,14,16,13,17,2,15,3,15,2,14,3,14]) false 59 := B.act
        (digits [15,2,15,3,14]) v381 rfl
  have v383 : B.Cell (digits [16,4,12,5,13,17,2,15,3,15,2,14,3,14]) false 120 := B.mul v379
        v382 rfl
  have v384 : B.Cell (digits [15,2,15,3,14,2,14,3,16,12,4,13,5,17]) false 120 := B.inv v383 rfl
  have v385 : B.Cell (digits [16,4,12,5,13,15,17]) false 5 := B.act (digits [16]) v108 rfl
  have v386 : B.Cell (digits [15,2,15,3,14,2,14,3,16,15,17]) false 125 := B.mul v384 v385 rfl
  have v387 : B.Cell (digits [15,2,15,3,14,2,14,3,12]) false 126 := B.mul v386 v44 rfl
  have v388 : B.Cell (digits [2,15,3,14,2,14,3,12,15]) false 128 := B.act (digits [14]) v387 rfl
  have v389 : B.Cell (digits [14,2,14,3,12,15,2,15,3]) false 134 := B.act (digits [2,14,3])
        v388 rfl
  have v390 : B.Cell (digits [13,16,12,17,2,14,3,12]) false 45 := B.act (digits [13]) v375 rfl
  have v391 : B.Cell (digits [16,14,12,17,2,14,3,12]) false 46 := B.mul v44 v390 rfl
  have v392 : B.Cell (digits [13,2,15,3,16,15,17,13,2,14,3,12]) false 15 := B.act (digits
        [13,2,15,3]) v46 rfl
  have v393 : B.Cell (digits [16,14,12,15,17,13,2,14,3,12]) false 61 := B.mul v391 v392 rfl
  have v394 : B.Cell (digits [13,2,15,3,12,16,13,17,2,15,3,13,2,14,3,12]) false 59 := B.act
        (digits [13,2,15,3,12]) v381 rfl
  have v395 : B.Cell (digits [16,14,12,15,13,17,2,15,3,13,2,14,3,12]) false 120 := B.mul v393
        v394 rfl
  have v396 : B.Cell (digits [13,2,15,3,12,2,14,3,16,12,14,13,15,17]) false 120 := B.inv v395 rfl
  have v397 : B.Cell (digits [16,14,12,15,13,17]) false 3 := B.act (digits [16]) v104 rfl
  have v398 : B.Cell (digits [13,2,15,3,12,2,14,3]) false 123 := B.mul v396 v397 rfl
  have v399 : B.Cell (digits [2,15,3,13,2,14,3,12]) false 123 := B.inv v398 rfl
  have v400 : B.Cell (digits [2,14,3,12,2,15,3,13]) false 131 := B.act (digits [2,14,3,12])
        v399 rfl
  have v401 : B.Cell (digits [12,2,14,3,13,2,15,3]) false 131 := B.inv v400 rfl
  have v402 : B.Cell (digits [2,14,3,13,2,15,3,12]) false 145 := B.act (digits
        [2,14,3,13,2,15,3]) v401 rfl
  have v403 : B.Cell (digits [2,14,3,14,13,2,15,3,12,2,14,3,15,2,15,3]) false 159 := B.act
        (digits [2,14,3,14,2,15,3]) v402 rfl
  have v404 : B.Cell (digits [14,12,2,14,3,15,2,15,3]) false 293 := B.mul v389 v403 rfl
  have v405 : B.Cell (digits [2,14,3,14,2,15,3,13,15]) false 293 := B.inv v404 rfl
  have v406 : B.Cell (digits [2,14,3,14,2,15,3,39]) false 295 := B.mul v405 v106 rfl
  have v407 : B.Cell (digits [12,8,13,9]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c23
  have v408 : B.Cell (digits [8,18,9,19]) false 1 := B.inv v138 rfl
  have v409 : B.Cell (digits [19,8,18,9]) false 3 := B.act (digits [19]) v408 rfl
  have v410 : B.Cell (digits [18,21,5,2,19,8,18,9,3,4,20,19]) false 11 := B.act (digits
        [18,21,5,2]) v409 rfl
  have v411 : B.Cell (digits [18,21,5,2,8,3,4,20,1,19]) false 13 := B.act (digits [18]) v255 rfl
  have v412 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,1,19]) false 24 := B.mul v410 v411 rfl
  have v413 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,19,1]) false 49 := B.mul v412 v11 rfl
  have v414 : B.Cell (digits [0,18,21,5,2,19,0,18,3,4,20,19,7,1]) false 766 := B.act (digits
        [0]) v72 rfl
  have v415 : B.Cell (digits [18,21,5,2,19,8,0,18,3,4,20,19,7,1]) false 815 := B.mul v413 v414 rfl
  have v416 : B.Cell (digits [0,18,21,5,2,19,9,18,3,4,20,19]) false 49 := B.inv v413 rfl
  have v417 : B.Cell (digits [18,21,5,2,19,9,18,3,4,20,19,0]) false 71 := B.act (digits
        [18,21,5,2,19,9,18,3,4,20,19]) v416 rfl
  have v418 : B.Cell (digits [0,6,18,21,5,2,19,9,18,3,4,20,19,0,7,1]) false 75 := B.act
        (digits [0,6]) v417 rfl
  have v419 : B.Cell (digits [18,21,5,2,19,8,0,9,18,3,4,20,19,0,7,1]) false 890 := B.mul v415
        v418 rfl
  have v420 : B.Cell (digits [6,18,21,5,2,19,1,18,3,4,20,19]) false 764 := B.inv v72 rfl
  have v421 : B.Cell (digits [18,21,5,2,19,1,18,3,4,20,19,6]) false 786 := B.act (digits
        [18,21,5,2,19,1,18,3,4,20,19]) v420 rfl
  have v422 : B.Cell (digits [0,6,1,18,21,5,2,19,1,18,3,4,20,19,6,0,7,1]) false 792 := B.act
        (digits [0,6,1]) v421 rfl
  have v423 : B.Cell (digits [18,21,5,2,19,8,0,9,1,18,3,4,20,19,6,0,7,1]) false 1682 := B.mul
        v419 v422 rfl
  have v424 : B.Cell (digits [0,6,1,7,18,21,5,2,19,0,8,1,9,18,3,4,20,19]) false 1682 := B.inv
        v423 rfl
  have v425 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,0,8,1,9]) false 1692 := B.act
        (digits [18,3,4,20,19]) v424 rfl
  have v426 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 1702 := B.mul v425
        v272 rfl
  have v427 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,0,8,1,9]) false 1520 := B.act (digits
        [3,4,20]) v266 rfl
  have v428 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 1530 := B.mul v427 v272 rfl
  have v429 : B.Cell (digits [6,4,26,5,11,7]) false 5 := B.act (digits [6]) v234 rfl
  have v430 : B.Cell (digits [4,6,26,5,11,7]) false 1081 := B.mul v127 v429 rfl
  have v431 : B.Cell (digits [4,7,5,6]) false 1082 := B.act (digits [4,7,5]) v128 rfl
  have v432 : B.Cell (digits [6,10,4,7,5,6,11,7]) false 1086 := B.act (digits [6,10]) v431 rfl
  have v433 : B.Cell (digits [4,6,26,7,5,6,11,7]) false 2167 := B.mul v430 v432 rfl
  have v434 : B.Cell (digits [6,10,7,4,27,5,10,6,11,7]) false 15 := B.act (digits [6,10,7])
        v242 rfl
  have v435 : B.Cell (digits [4,6,26,7,27,5,10,6,11,7]) false 2182 := B.mul v433 v434 rfl
  have v436 : B.Cell (digits [6,10,7,11,4,26,6,27,7,5]) false 2182 := B.inv v435 rfl
  have v437 : B.Cell (digits [6,20,0,21,27,7]) false 3 := B.act (digits [6]) v252 rfl
  have v438 : B.Cell (digits [20,8,0,21,27,7]) false 4 := B.mul v132 v437 rfl
  have v439 : B.Cell (digits [20,9,21,6]) false 7 := B.act (digits [20,9,21]) v133 rfl
  have v440 : B.Cell (digits [6,26,20,9,21,6,27,7]) false 11 := B.act (digits [6,26]) v439 rfl
  have v441 : B.Cell (digits [20,8,0,9,21,6,27,7]) false 15 := B.mul v438 v440 rfl
  have v442 : B.Cell (digits [20,1,21,26]) false 7 := B.act (digits [20,1,21]) v253 rfl
  have v443 : B.Cell (digits [6,26,7,20,1,21,26,6,27,7]) false 13 := B.act (digits [6,26,7])
        v442 rfl
  have v444 : B.Cell (digits [20,8,0,9,1,21,26,6,27,7]) false 28 := B.mul v441 v443 rfl
  have v445 : B.Cell (digits [6,26,7,27,20,0,8,1,9,21]) false 28 := B.inv v444 rfl
  have v446 : B.Cell (digits [20,8,0,9,1,23,21]) false 12 := B.act (digits [20]) v272 rfl
  have v447 : B.Cell (digits [6,26,7,27,20,23,21]) false 40 := B.mul v445 v446 rfl
  have v448 : B.Cell (digits [20,22,21,25]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 10) * ((X 11) * ((X 10)⁻¹ * ((X 12)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c15
  have v449 : B.Cell (digits [6,26,7,27,25]) false 41 := B.mul v447 v448 rfl
  have v450 : B.Cell (digits [4,6,26,7,27,25,5]) false 43 := B.act (digits [4]) v449 rfl
  have v451 : B.Cell (digits [6,10,7,11,4,25,5]) false 2225 := B.mul v436 v450 rfl
  have v452 : B.Cell (digits [22,0,8,1,9]) false 10 := B.inv v272 rfl
  have v453 : B.Cell (digits [4,22,0,8,1,9,5]) false 12 := B.act (digits [4]) v452 rfl
  have v454 : B.Cell (digits [8,4,0,5,1,9]) false 501 := B.act (digits [8]) v60 rfl
  have v455 : B.Cell (digits [4,8,0,5,1,9]) false 502 := B.mul v231 v454 rfl
  have v456 : B.Cell (digits [8,0,4,9,5,8,1,9]) false 11 := B.act (digits [8,0]) v238 rfl
  have v457 : B.Cell (digits [4,8,0,9,5,8,1,9]) false 513 := B.mul v455 v456 rfl
  have v458 : B.Cell (digits [4,1,5,0]) false 505 := B.act (digits [4,1,5]) v61 rfl
  have v459 : B.Cell (digits [8,0,9,4,1,5,0,8,1,9]) false 511 := B.act (digits [8,0,9]) v458 rfl
  have v460 : B.Cell (digits [4,8,0,9,1,5,0,8,1,9]) false 1024 := B.mul v457 v459 rfl
  have v461 : B.Cell (digits [4,22,5,0,8,1,9]) false 1036 := B.mul v453 v460 rfl
  have v462 : B.Cell (digits [4,22,5,23]) false 1046 := B.mul v461 v272 rfl
  have v463 : B.Cell (digits [22,4,23,5]) false 1046 := B.inv v462 rfl
  have v464 : B.Cell (digits [23,4,22,5]) false 1048 := B.act (digits [23]) v462 rfl
  have v465 : B.Cell (digits [4,22,24,5,23,4,22,25,23,5]) false 1056 := B.act (digits
        [4,22,24,5]) v464 rfl
  have v466 : B.Cell (digits [22,4,24,5,23,4,22,25,23,5]) false 2102 := B.mul v463 v465 rfl
  have v467 : B.Cell (digits [23,25,11,29]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 11)⁻¹ * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 14)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c24
  have v468 : B.Cell (digits [28,22,24]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 14) * ((X 11) * ((X 12) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c25
  have v469 : B.Cell (digits [23,25,11,22,24]) false 2 := B.mul v467 v468 rfl
  have v470 : B.Cell (digits [22,24,23,25,11]) false 6 := B.act (digits [22,24]) v469 rfl
  have v471 : B.Cell (digits [4,22,24,23,25,11,5]) false 8 := B.act (digits [4]) v470 rfl
  have v472 : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 2110 := B.mul v466 v471 rfl
  have v473 : B.Cell (digits [5,11,4,26]) false 7 := B.act (digits [5,11,4]) v233 rfl
  have v474 : B.Cell (digits [26,18,5,11,4,26,19,27]) false 11 := B.act (digits [26,18]) v473 rfl
  have v475 : B.Cell (digits [5,10,4,18,5,11,4,26,19,27]) false 12 := B.mul v232 v474 rfl
  have v476 : B.Cell (digits [26,18,27,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false 20 :=
        B.act (digits [26,18,27,19]) v475 rfl
  have v477 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false
        32 := B.mul v475 v476 rfl
  have v478 : B.Cell (digits [27,18,26,31]) false 1 := by
    apply (good _ _).mpr
    change R 1 ((X 13)⁻¹ * ((X 9) * ((X 13) * ((X 15)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c27
  have v479 : B.Cell (digits [30,19,27,18,26,31,18,31]) false 5 := B.act (digits [30,19]) v478 rfl
  have v480 : B.Cell (digits [27,18,26,19,27,18,26,31,18,31]) false 6 := B.mul v478 v479 rfl
  have v481 : B.Cell (digits [30,19,30,19]) true 1 := by
    apply (odd _ _).mpr
    change R 1 ((X 15) * ((X 9)⁻¹ * ((X 15) * ((X 9)⁻¹ * (1))))) j
    simpa only [mul_assoc, mul_one] using h.c28
  have v482 : B.Cell (digits [27,18,26,19,27,18,26,19]) true 7 := B.mul v480 v481 rfl
  have v483 : B.Cell (digits [18,27,19,26,18,27,19,26]) true 7 := B.inv v482 rfl
  have v484 : B.Cell (digits [26,18,27,19,26,18,27,19]) true 9 := B.act (digits [26]) v483 rfl
  have v485 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,19]) true 41 := B.mul v477
        v484 rfl
  have v486 : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 43 := B.act
        (digits [4]) v485 rfl
  have v487 : B.Cell (digits [4,18,5,10,4,19,5,11,4,18,5,10,4,19,5,11]) true 43 := B.inv v486 rfl
  have v488 : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 53 := B.act
        (digits [10,4,19,5,11]) v487 rfl
  have v489 : B.Cell (digits [15,4,12,5,13]) false 5 := B.act (digits [15]) v108 rfl
  have v490 : B.Cell (digits [18,3,4,20,3,4,20,0,19,1,18,21,5,2,21,5,2,19]) false 41 := B.act
        (digits [18,3,4,20,3,4,20,19]) v11 rfl
  have v491 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,19,9]) false 59 := B.act (digits
        [18,3,4,20,19]) v416 rfl
  have v492 : B.Cell (digits [8,18,21,5,2,19,7,18,3,4,20,19]) false 1355 := B.inv v139 rfl
  have v493 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,21,5,2,19,7,18,3,4,20,19]) false 1414 :=
        B.mul v491 v492 rfl
  have v494 : B.Cell (digits [18,3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,19,7]) false 1424 := B.act
        (digits [18,3,4,20,19]) v493 rfl
  have v495 : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 1465 := B.mul v490
        v494 rfl
  have v496 : B.Cell (digits [3,4,20,3,4,20,19,0,18,1,21,5,2,21,5,2]) false 39 := B.act
        (digits [3,4,20,3,4,20]) v13 rfl
  have v497 : B.Cell (digits [8,21,5,2,7,3,4,20]) false 1341 := B.inv v135 rfl
  have v498 : B.Cell (digits [3,4,20,0,21,5,2,21,5,2,7,3,4,20]) false 1354 := B.mul v316 v497 rfl
  have v499 : B.Cell (digits [3,4,20,3,4,20,0,21,5,2,21,5,2,7]) false 1360 := B.act (digits
        [3,4,20]) v498 rfl
  have v500 : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 1399 := B.mul v496
        v499 rfl
  have v501 : B.Cell (digits [18,3,4,20,3,4,20,6,19,7,18,21,5,2,21,5,2,19]) false 17 := B.act
        (digits [18,3,4,20,3,4,20,19]) v71 rfl
  have v502 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,19,1]) false 774 := B.act (digits
        [18,3,4,20,19]) v420 rfl
  have v503 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,21,5,2,19,9,18,3,4,20,19]) false 823 :=
        B.mul v502 v416 rfl
  have v504 : B.Cell (digits [18,3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,19,9]) false 833 := B.act
        (digits [18,3,4,20,19]) v503 rfl
  have v505 : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 850 := B.mul v501
        v504 rfl
  have v506 : B.Cell (digits [3,4,20,3,4,20,19,6,18,7,21,5,2,21,5,2]) false 15 := B.act (digits
        [3,4,20,3,4,20]) v74 rfl
  have v507 : B.Cell (digits [3,4,20,6,21,5,2,21,5,2,9,3,4,20]) false 735 := B.mul v306 v258 rfl
  have v508 : B.Cell (digits [3,4,20,3,4,20,6,21,5,2,21,5,2,9]) false 741 := B.act (digits
        [3,4,20]) v507 rfl
  have v509 : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 756 := B.mul v506
        v508 rfl
  have v510 : B.Cell (digits [0,18,6,19,7,1]) false 3 := B.act (digits [0]) v71 rfl
  have v511 : B.Cell (digits [18,0,6,19,7,1]) false 28 := B.mul v11 v510 rfl
  have v512 : B.Cell (digits [0,6,18,1,19,0,7,1]) false 35 := B.act (digits [0,6]) v177 rfl
  have v513 : B.Cell (digits [18,0,6,1,19,0,7,1]) false 63 := B.mul v511 v512 rfl
  have v514 : B.Cell (digits [18,7,19,6]) false 7 := B.act (digits [18,7,19]) v73 rfl
  have v515 : B.Cell (digits [0,6,1,18,7,19,6,0,7,1]) false 13 := B.act (digits [0,6,1]) v514 rfl
  have v516 : B.Cell (digits [18,0,6,1,7,19,6,0,7,1]) false 76 := B.mul v513 v515 rfl
  have v517 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,19,6,0,7,1,18,3,4,20,3,4,20,19]) false
        92 := B.act (digits [18,21,5,2,21,5,2,19]) v516 rfl
  have v518 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,19,7,18,3,4,20,19]) false 774 :=
        B.act (digits [18,21,5,2,19]) v72 rfl
  have v519 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,3,4,20,19,9]) false 2129 :=
        B.mul v518 v139 rfl
  have v520 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,19,9,18,3,4,20,19]) false 1365 :=
        B.act (digits [18,21,5,2,19]) v139 rfl
  have v521 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1]) false 1414 := B.mul
        v520 v413 rfl
  have v522 : B.Cell (digits [8,18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1,9]) false 1416 :=
        B.act (digits [8]) v521 rfl
  have v523 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,18,3,4,20,3,4,20,19,1,9]) false 3545 :=
        B.mul v519 v522 rfl
  have v524 : B.Cell (digits [8,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) false 2129 :=
        B.inv v519 rfl
  have v525 : B.Cell (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8]) false 2163 :=
        B.act (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) v524 rfl
  have v526 : B.Cell (digits [8,0,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8,1,9]) false 2167
        := B.act (digits [8,0]) v525 rfl
  have v527 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,18,3,4,20,3,4,20,19,8,1,9]) false 5712
        := B.mul v523 v526 rfl
  have v528 : B.Cell (digits [0,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) false 1414 := B.inv
        v521 rfl
  have v529 : B.Cell (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0]) false 1448 := B.act
        (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) v528 rfl
  have v530 : B.Cell (digits [8,0,9,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        1454 := B.act (digits [8,0,9]) v529 rfl
  have v531 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        7166 := B.mul v527 v530 rfl
  have v532 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,0,8,1,9]) false 7258
        := B.mul v517 v531 rfl
  have v533 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 7268 :=
        B.mul v532 v272 rfl
  have v534 : B.Cell (digits [0,19,6,18,7,1]) false 5 := B.act (digits [0]) v74 rfl
  have v535 : B.Cell (digits [19,0,6,18,7,1]) false 32 := B.mul v13 v534 rfl
  have v536 : B.Cell (digits [0,19,1,18]) false 27 := B.inv v13 rfl
  have v537 : B.Cell (digits [19,1,18,0]) false 33 := B.act (digits [19,1,18]) v536 rfl
  have v538 : B.Cell (digits [0,6,19,1,18,0,7,1]) false 37 := B.act (digits [0,6]) v537 rfl
  have v539 : B.Cell (digits [19,0,6,1,18,0,7,1]) false 69 := B.mul v535 v538 rfl
  have v540 : B.Cell (digits [6,19,7,18]) false 3 := B.inv v74 rfl
  have v541 : B.Cell (digits [19,7,18,6]) false 9 := B.act (digits [19,7,18]) v540 rfl
  have v542 : B.Cell (digits [0,6,1,19,7,18,6,0,7,1]) false 15 := B.act (digits [0,6,1]) v541 rfl
  have v543 : B.Cell (digits [19,0,6,1,7,18,6,0,7,1]) false 84 := B.mul v539 v542 rfl
  have v544 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,6,0,7,1,3,4,20,3,4,20]) false 96 :=
        B.act (digits [21,5,2,21,5,2]) v543 rfl
  have v545 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,7,3,4,20]) false 732 := B.act (digits
        [21,5,2]) v68 rfl
  have v546 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,3,4,20,9]) false 2073 := B.mul v545 v135 rfl
  have v547 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,9,3,4,20]) false 1347 := B.act (digits
        [21,5,2]) v135 rfl
  have v548 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,3,4,20,1]) false 1358 := B.mul v547 v255 rfl
  have v549 : B.Cell (digits [8,21,5,2,21,5,2,6,3,4,20,3,4,20,1,9]) false 1360 := B.act (digits
        [8]) v548 rfl
  have v550 : B.Cell (digits [21,5,2,21,5,2,0,6,3,4,20,3,4,20,1,9]) false 3433 := B.mul v546
        v549 rfl
  have v551 : B.Cell (digits [8,21,5,2,21,5,2,1,3,4,20,3,4,20]) false 2073 := B.inv v546 rfl
  have v552 : B.Cell (digits [21,5,2,21,5,2,1,3,4,20,3,4,20,8]) false 2099 := B.act (digits
        [21,5,2,21,5,2,1,3,4,20,3,4,20]) v551 rfl
  have v553 : B.Cell (digits [8,0,21,5,2,21,5,2,1,3,4,20,3,4,20,8,1,9]) false 2103 := B.act
        (digits [8,0]) v552 rfl
  have v554 : B.Cell (digits [21,5,2,21,5,2,0,6,1,3,4,20,3,4,20,8,1,9]) false 5536 := B.mul
        v550 v553 rfl
  have v555 : B.Cell (digits [0,21,5,2,21,5,2,7,3,4,20,3,4,20]) false 1358 := B.inv v548 rfl
  have v556 : B.Cell (digits [21,5,2,21,5,2,7,3,4,20,3,4,20,0]) false 1384 := B.act (digits
        [21,5,2,21,5,2,7,3,4,20,3,4,20]) v555 rfl
  have v557 : B.Cell (digits [8,0,9,21,5,2,21,5,2,7,3,4,20,3,4,20,0,8,1,9]) false 1390 := B.act
        (digits [8,0,9]) v556 rfl
  have v558 : B.Cell (digits [21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,0,8,1,9]) false 6926 :=
        B.mul v554 v557 rfl
  have v559 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,0,8,1,9]) false 7022
        := B.mul v544 v558 rfl
  have v560 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 7032 :=
        B.mul v559 v272 rfl
  refine ⟨?_, ?_⟩
  · constructor
    · have b : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 18432 :=
        B.rest v72 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))))))))))) 1 at v
      change R 18432 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X 10)⁻¹ *
          (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,0,3,4,20,7]) false 18432 :=
        B.rest v68 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 18432 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 3))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          3))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 18432 :=
        B.rest v139 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))))))))))) 1 at v
      change R 18432 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X 10)⁻¹ *
          (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,6,3,4,20,9]) false 18432 :=
        B.rest v135 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          4)⁻¹ * (1))))))))) 1 at v
      change R 18432 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 4))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          4))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          4)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X
          2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ *
          (X 1))⁻¹ * ((X 9))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X
          1) * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) *
          (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 18432 :=
        B.rest v189 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 18432 (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹) * ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹)⁻¹) 1
      have hw : (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) *
          ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹) =
          ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 18432 :=
        B.rest v191 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 18432 (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹)⁻¹) 1
      have hw : (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)
          * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹)
          = ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,8,3,11]) false 18432 :=
        B.rest v192 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,8,3,11]) false 18432 :=
        B.rest v192 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 18432 :=
        B.rest v47 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 18432 :=
        B.rest v47 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 18432 :=
        B.rest v229 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
          0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          (1))))))))))))))))))))))) 1 at v
      change R 18432 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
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
    · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 18432 :=
        B.rest v229 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
          0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          (1))))))))))))))))))))))) 1 at v
      change R 18432 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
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
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
      have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
      have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 18432 :=
        B.rest v230 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
          at v
      change R 18432 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
      have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
          * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 18432 :=
        B.rest v230 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
          at v
      change R 18432 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
      have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
          * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,2,2]) false 18432 :=
        B.rest v209 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 18432 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 18432 :=
        B.rest v209 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 18432 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,6,3,7]) false 18432 :=
        B.rest v92 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,6,3,7]) false 18432 :=
        B.rest v92 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [8,10,9,11]) false 18432 :=
        B.rest v248 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [8,10,9,11]) false 18432 :=
        B.rest v248 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 18432 :=
        B.rest v290 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          0)⁻¹ * (1))))))))) 1 at v
      change R 18432 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
          * ((X 0)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 18432 :=
        B.rest v290 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          0)⁻¹ * (1))))))))) 1 at v
      change R 18432 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
          * ((X 0)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 18432 :=
        B.rest v355 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 18432 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
          (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
          0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 18432 :=
        B.rest v355 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 18432 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
          (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
          0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,14,5]) false 18432 :=
        B.rest v365 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [15,4,14,5]) false 18432 :=
        B.rest v365 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 18432 :=
        B.rest v406 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 18432 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 18432 :=
        B.rest v406 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 18432 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,13,15]) false 18432 :=
        B.rest v103 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,13,15]) false 18432 :=
        B.rest v103 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,0,5,1]) false 18432 :=
        B.rest v60 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,0,5,1]) false 18432 :=
        B.rest v60 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,6,5,7]) false 18432 :=
        B.rest v127 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,6,5,7]) false 18432 :=
        B.rest v127 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,8,5,9]) false 18432 :=
        B.rest v231 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,8,5,9]) false 18432 :=
        B.rest v231 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 18432 :=
        B.rest v407 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 18432 :=
        B.rest v407 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 18432 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 18432 :=
        B.rest v426 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹
          * ((X 3)⁻¹ * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ *
          (1)))))))))))))))) 1 at v
      change R 18432 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) = ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 18432 :=
        B.rest v428 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) 1 at v
      change R 18432 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X
          10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 10)⁻¹
          * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) = ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X
          0)⁻¹ * ((X 3)⁻¹ * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
      have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
      have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 18432 :=
        B.rest v451 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
          (1)))))))) 1 at v
      change R 18432 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
          ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 18432 :=
        B.rest v451 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
          (1)))))))) 1 at v
      change R 18432 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
          ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹) 1
      have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹) 1
      have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 18432 :=
        B.rest v472 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X
          5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
      change R 18432 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
          ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
          2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 18432 :=
        B.rest v472 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X
          5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
      change R 18432 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
          ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
          2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) *
          (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
      have hw : (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) * (X
          2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X
          9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
      have hw : (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9)⁻¹ *
          (X 2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 18432 :=
        B.rest v486 rfl (by decide)
      have v := (odd _ _).mp b
      change R 18432 ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X
          2)⁻¹ * ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ *
          (1))))))))))))))))) j at v
      change R 18432 (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) *
          ((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) j
      have hw : (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X
          5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = ((X 5) *
          ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5) * ((X 2)
          * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * (1))))))))))))))))) :=
          by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 18432 :=
        B.rest v488 rfl (by decide)
      have v := (odd _ _).mp b
      change R 18432 ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X
          2)⁻¹ * ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ *
          (1))))))))))))))))) j at v
      change R 18432 (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) *
          ((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) j
      have hw : (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X
          5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = ((X 5) *
          ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5) * ((X 2)
          * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * (1))))))))))))))))) :=
          by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 18432 :=
        B.rest v489 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 18432 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 18432 :=
        B.rest v489 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 18432 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,39]) false 18432 :=
        B.rest v105 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 18432 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,39]) false 18432 :=
        B.rest v105 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 18432 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
          2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X
          2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ *
          (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X
          1))⁻¹ * ((X 9))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 18432 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 (1) 1 at v
      change R 18432 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) *
          ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1)
          * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9)
          * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X
          9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 18432 :=
        B.rest v495 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0)
          * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 18432 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          3))⁻¹) 1
      have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          3))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 18432 :=
        B.rest v500 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
          0) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹
          * (1))))))))))))))))) 1 at v
      change R 18432 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
    · have b : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 18432 :=
        B.rest v505 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3)
          * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 18432 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          4))⁻¹) 1
      have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          4))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 18432 :=
        B.rest v509 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
          3) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 4)⁻¹
          * (1))))))))))))))))) 1 at v
      change R 18432 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
    · have b : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 18432 :=
        B.rest v533 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X
          0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) *
          ((X 10) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
      change R 18432 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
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
    · have b : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 18432 :=
        B.rest v560 rfl (by decide)
      have v := (good _ _).mp b
      change R 18432 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ *
          ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹
          * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
      change R 18432 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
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
    · have b : B.Cell (digits [2,4,3,13]) false 1344 :=
        B.rest v47 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 1344 :=
        B.rest v47 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 1344 :=
        B.rest v209 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 1344 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 1344 :=
        B.rest v209 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 1344 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,14,5]) false 1344 :=
        B.rest v365 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [15,4,14,5]) false 1344 :=
        B.rest v365 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 1344 :=
        B.rest v406 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 1344 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 1344 :=
        B.rest v406 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 1344 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,8,13,9]) false 1344 :=
        B.rest v407 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 1344 :=
        B.rest v407 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v140 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 1344 :=
        B.rest v489 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 1344 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 1344 :=
        B.rest v489 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 1344 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,39]) false 1344 :=
        B.rest v105 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 1344 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,39]) false 1344 :=
        B.rest v105 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 1344 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v

theorem transfer_vector {d k : ℕ} {η : ℝ} {Z : Rect d k}
    {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Step η Z Z (X i) (Y i)) (he : 0 ≤ η)
    (h : Full (Bound Z η 1) X (-1)) :
    Arch.Seed (Bound Z η 18432) (restore X) (-1) ∧
    Chord.Pair (Bound Z η 1344) (restore X) (-1) :=
  recover X (metricBook m he) (-1) (Bound Z η) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) h

#print axioms transfer_vector
end
end MIPStar.Connes.Phase3Gap.ThinVector
