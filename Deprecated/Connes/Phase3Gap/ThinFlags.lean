import Connes.Braid.Vector
import Deprecated.Connes.Phase3Gap.Chord

/-! The signed-word derivation with an explicit price for each cell.
Only the initial hypotheses and the numeric bounds have changed. -/
namespace MIPStar.Connes.Phase3Gap.ThinFlags
open Square Crest Braid
open Fuse (Ledger digits metricBook)
noncomputable section

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem recover {G : Type} [Group G] (X : Fin 20 → G) (B : Ledger X) (j : G)
    (R : ℕ → G → G → Prop) (good : ∀ r p, B.defect false r p ↔ R r p 1)
    (odd : ∀ r p, B.defect true r p ↔ R r p j) (h : Rows (R 16) X j) :
    Arch.Seed (R 19200) (restore X) j ∧
    Chord.Pair (R 1344) (restore X) j := by
  have v0 : B.Cell (digits [32,32,32,1]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 16) * ((X 16) * ((X 16) * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c7
  have v1 : B.Cell (digits [0,33,33,33]) false 16 := B.inv v0 rfl
  have v2 : B.Cell (digits [18,0,33,33,33,19]) false 18 := B.act (digits [18]) v1 rfl
  have v3 : B.Cell (digits [1,32,32,32]) false 18 := B.act (digits [1]) v0 rfl
  have v4 : B.Cell (digits [18,32,32,32,19,1,32,32,32,18,33,33,33,19]) false 28 := B.act
        (digits [18,32,32,32,19]) v3 rfl
  have v5 : B.Cell (digits [18,0,19,1,32,32,32,18,33,33,33,19]) false 46 := B.mul v2 v4 rfl
  have v6 : B.Cell (digits [18,32,19,33]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 9) * ((X 16) * ((X 9)⁻¹ * ((X 16)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c3
  have v7 : B.Cell (digits [32,18,32,19,33,33]) false 18 := B.act (digits [32]) v6 rfl
  have v8 : B.Cell (digits [18,32,32,19,33,33]) false 34 := B.mul v6 v7 rfl
  have v9 : B.Cell (digits [32,32,18,32,19,33,33,33]) false 20 := B.act (digits [32,32]) v6 rfl
  have v10 : B.Cell (digits [18,32,32,32,19,33,33,33]) false 54 := B.mul v8 v9 rfl
  have v11 : B.Cell (digits [18,0,19,1]) false 100 := B.mul v5 v10 rfl
  have v12 : B.Cell (digits [0,18,1,19]) false 100 := B.inv v11 rfl
  have v13 : B.Cell (digits [19,0,18,1]) false 102 := B.act (digits [19]) v12 rfl
  have v14 : B.Cell (digits [18,21,5,2,19,0,18,1,3,4,20,19]) false 110 := B.act (digits
        [18,21,5,2]) v13 rfl
  have v15 : B.Cell (digits [34,32,34,3]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 17) * ((X 16) * ((X 17) * ((X 1)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c9
  have v16 : B.Cell (digits [2,35,33,35]) false 16 := B.inv v15 rfl
  have v17 : B.Cell (digits [0,0,0,35]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 0) * ((X 0) * ((X 0) * ((X 17)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c8
  have v18 : B.Cell (digits [34,1,1,1]) false 16 := B.inv v17 rfl
  have v19 : B.Cell (digits [32,32,32,0,33,33,33,33,33,33]) false 22 := B.act (digits
        [32,32,32]) v1 rfl
  have v20 : B.Cell (digits [0,0,33,33,33,33,33,33]) false 38 := B.mul v1 v19 rfl
  have v21 : B.Cell (digits [32,32,32,32,32,32,0,33,33,33,33,33,33,33,33,33]) false 28 := B.act
        (digits [32,32,32,32,32,32]) v1 rfl
  have v22 : B.Cell (digits [0,0,0,33,33,33,33,33,33,33,33,33]) false 66 := B.mul v20 v21 rfl
  have v23 : B.Cell (digits [34,33,33,33,33,33,33,33,33,33]) false 82 := B.mul v18 v22 rfl
  have v24 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,34,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 102 := B.act (digits [32,32,32,32,32,32,32,32,32,32])
        v23 rfl
  have v25 : B.Cell (digits
        [34,32,34,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 184 := B.mul
        v23 v24 rfl
  have v26 : B.Cell (digits [2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false
        200 := B.mul v16 v25 rfl
  have v27 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33]) false 54 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v1 rfl
  have v28 : B.Cell (digits [2,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33]) false 254 := B.mul v26 v27 rfl
  have v29 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3]) false
        200 := B.inv v26 rfl
  have v30 : B.Cell (digits [3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false
        202 := B.act (digits [3]) v29 rfl
  have v31 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         3,33,33,33]) false 246 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v30 rfl
  have v32 : B.Cell (digits [2,0,3,33,33,33]) false 500 := B.mul v28 v31 rfl
  have v33 : B.Cell (digits [2,0,3,1]) false 516 := B.mul v32 v0 rfl
  have v34 : B.Cell (digits [21,5,2,0,3,1,4,20]) false 520 := B.act (digits [21,5]) v33 rfl
  have v35 : B.Cell (digits [4,0,5,1]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c17
  have v36 : B.Cell (digits [0,4,1,5]) false 16 := B.inv v35 rfl
  have v37 : B.Cell (digits [5,0,4,1]) false 18 := B.act (digits [5]) v36 rfl
  have v38 : B.Cell (digits [21,5,0,4,1,20]) false 20 := B.act (digits [21]) v37 rfl
  have v39 : B.Cell (digits [21,5,2,0,3,4,1,20]) false 540 := B.mul v34 v38 rfl
  have v40 : B.Cell (digits [20,6,21,1]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 10) * ((X 3) * ((X 10)⁻¹ * ((X 0)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c0
  have v41 : B.Cell (digits [0,20,7,21]) false 16 := B.inv v40 rfl
  have v42 : B.Cell (digits [21,0,20,7]) false 18 := B.act (digits [21]) v41 rfl
  have v43 : B.Cell (digits [21,5,2,0,3,4,20,7]) false 558 := B.mul v39 v42 rfl
  have v44 : B.Cell (digits [18,21,5,2,0,3,4,20,7,19]) false 560 := B.act (digits [18]) v43 rfl
  have v45 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,7,19]) false 670 := B.mul v14 v44 rfl
  have v46 : B.Cell (digits [18,6,19,7]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 9) * ((X 3) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c13
  have v47 : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 686 := B.mul v45 v46 rfl
  have v48 : B.Cell (digits [6,18,7,19]) false 16 := B.inv v46 rfl
  have v49 : B.Cell (digits [19,6,18,7]) false 18 := B.act (digits [19]) v48 rfl
  have v50 : B.Cell (digits [18,21,5,2,19,6,18,7,3,4,20,19]) false 26 := B.act (digits
        [18,21,5,2]) v49 rfl
  have v51 : B.Cell (digits [16,16,3]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 8) * ((X 8) * ((X 1)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c18
  have v52 : B.Cell (digits [2,17,17]) false 16 := B.inv v51 rfl
  have v53 : B.Cell (digits [17,17,2]) false 20 := B.act (digits [17,17]) v52 rfl
  have v54 : B.Cell (digits [2,6,17,17,2,7,3]) false 24 := B.act (digits [2,6]) v53 rfl
  have v55 : B.Cell (digits [16,16,6,17,17,2,7,3]) false 40 := B.mul v51 v54 rfl
  have v56 : B.Cell (digits [2,6,3,16,16,7,17,17]) false 40 := B.inv v55 rfl
  have v57 : B.Cell (digits [16,0,17,7]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 8) * ((X 0) * ((X 8)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c5
  have v58 : B.Cell (digits [6,16,1,17]) false 16 := B.inv v57 rfl
  have v59 : B.Cell (digits [16,6,16,1,17,17]) false 18 := B.act (digits [16]) v58 rfl
  have v60 : B.Cell (digits [2,0,17,17,2,1,3]) false 24 := B.act (digits [2,0]) v53 rfl
  have v61 : B.Cell (digits [16,16,0,17,17,2,1,3]) false 40 := B.mul v51 v60 rfl
  have v62 : B.Cell (digits [16,6,17,2,1,3]) false 58 := B.mul v59 v61 rfl
  have v63 : B.Cell (digits [16,6,17,1]) false 574 := B.mul v62 v33 rfl
  have v64 : B.Cell (digits [16,16,6,17,1,17]) false 576 := B.act (digits [16]) v63 rfl
  have v65 : B.Cell (digits [2,6,3,16,1,17]) false 616 := B.mul v56 v64 rfl
  have v66 : B.Cell (digits [2,6,3,7]) false 632 := B.mul v65 v57 rfl
  have v67 : B.Cell (digits [21,5,2,6,3,7,4,20]) false 636 := B.act (digits [21,5]) v66 rfl
  have v68 : B.Cell (digits [16,4,17,14]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 8) * ((X 2) * ((X 8)⁻¹ * ((X 7) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c20
  have v69 : B.Cell (digits [15,16,6,17,1,14]) false 576 := B.act (digits [15]) v63 rfl
  have v70 : B.Cell (digits [16,4,6,17,1,14]) false 592 := B.mul v68 v69 rfl
  have v71 : B.Cell (digits [15,16,5,17]) false 16 := B.inv v68 rfl
  have v72 : B.Cell (digits [16,5,17,15]) false 22 := B.act (digits [16,5,17]) v71 rfl
  have v73 : B.Cell (digits [15,0,16,5,17,15,1,14]) false 26 := B.act (digits [15,0]) v72 rfl
  have v74 : B.Cell (digits [16,4,6,5,17,15,1,14]) false 618 := B.mul v70 v73 rfl
  have v75 : B.Cell (digits [0,16,7,17]) false 574 := B.inv v63 rfl
  have v76 : B.Cell (digits [16,7,17,0]) false 580 := B.act (digits [16,7,17]) v75 rfl
  have v77 : B.Cell (digits [15,0,14,16,7,17,0,15,1,14]) false 586 := B.act (digits [15,0,14])
        v76 rfl
  have v78 : B.Cell (digits [16,4,6,5,7,17,0,15,1,14]) false 1204 := B.mul v74 v77 rfl
  have v79 : B.Cell (digits [4,12,5,39]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 19)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c19
  have v80 : B.Cell (digits [14,12,39]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 7) * ((X 6) * ((X 19)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c30
  have v81 : B.Cell (digits [38,13,15]) false 16 := B.inv v80 rfl
  have v82 : B.Cell (digits [4,12,5,13,15]) false 32 := B.mul v79 v81 rfl
  have v83 : B.Cell (digits [14,12,4,13,5]) false 32 := B.inv v82 rfl
  have v84 : B.Cell (digits [12,4,13,5,14]) false 40 := B.act (digits [12,4,13,5]) v83 rfl
  have v85 : B.Cell (digits [14,0,12,4,13,5,14,1,15]) false 44 := B.act (digits [14,0]) v84 rfl
  have v86 : B.Cell (digits [4,12,5,13,0,12,4,13,5,14,1,15]) false 76 := B.mul v82 v85 rfl
  have v87 : B.Cell (digits [14,0,15,4,12,5,13,1,12,4,13,5]) false 76 := B.inv v86 rfl
  have v88 : B.Cell (digits [2,4,3,13]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c16
  have v89 : B.Cell (digits [12,2,0,3,1,13]) false 518 := B.act (digits [12]) v33 rfl
  have v90 : B.Cell (digits [2,4,0,3,1,13]) false 534 := B.mul v88 v89 rfl
  have v91 : B.Cell (digits [12,2,5,3]) false 16 := B.inv v88 rfl
  have v92 : B.Cell (digits [2,5,3,12]) false 22 := B.act (digits [2,5,3]) v91 rfl
  have v93 : B.Cell (digits [12,0,2,5,3,12,1,13]) false 26 := B.act (digits [12,0]) v92 rfl
  have v94 : B.Cell (digits [2,4,0,5,3,12,1,13]) false 560 := B.mul v90 v93 rfl
  have v95 : B.Cell (digits [0,2,1,3]) false 516 := B.inv v33 rfl
  have v96 : B.Cell (digits [2,1,3,0]) false 522 := B.act (digits [2,1,3]) v95 rfl
  have v97 : B.Cell (digits [12,0,13,2,1,3,0,12,1,13]) false 528 := B.act (digits [12,0,13])
        v96 rfl
  have v98 : B.Cell (digits [2,4,0,5,1,3,0,12,1,13]) false 1088 := B.mul v94 v97 rfl
  have v99 : B.Cell (digits [12,0,13,1,2,0,4,1,5,3]) false 1088 := B.inv v98 rfl
  have v100 : B.Cell (digits [2,4,0,5,1,3]) false 18 := B.act (digits [2]) v35 rfl
  have v101 : B.Cell (digits [12,0,13,1]) false 1106 := B.mul v99 v100 rfl
  have v102 : B.Cell (digits [0,12,1,13]) false 1106 := B.inv v101 rfl
  have v103 : B.Cell (digits [4,0,12,1,13,5]) false 1108 := B.act (digits [4]) v102 rfl
  have v104 : B.Cell (digits [0,4,12,1,13,5]) false 1124 := B.mul v36 v103 rfl
  have v105 : B.Cell (digits [0,5,1,4]) false 22 := B.act (digits [0,5,1]) v35 rfl
  have v106 : B.Cell (digits [4,12,0,5,1,4,13,5]) false 26 := B.act (digits [4,12]) v105 rfl
  have v107 : B.Cell (digits [0,4,12,5,1,4,13,5]) false 1150 := B.mul v104 v106 rfl
  have v108 : B.Cell (digits [0,13,1,12]) false 1112 := B.act (digits [0,13,1]) v101 rfl
  have v109 : B.Cell (digits [4,12,5,0,13,1,12,4,13,5]) false 1118 := B.act (digits [4,12,5])
        v108 rfl
  have v110 : B.Cell (digits [0,4,12,5,13,1,12,4,13,5]) false 2268 := B.mul v107 v109 rfl
  have v111 : B.Cell (digits [4,12,5,13,0,12,4,13,5,1]) false 2268 := B.inv v110 rfl
  have v112 : B.Cell (digits [14,0,15,1]) false 2344 := B.mul v87 v111 rfl
  have v113 : B.Cell (digits [0,14,1,15]) false 2344 := B.inv v112 rfl
  have v114 : B.Cell (digits [15,0,14,1]) false 2346 := B.act (digits [15]) v113 rfl
  have v115 : B.Cell (digits [16,4,6,5,7,17]) false 3550 := B.mul v78 v114 rfl
  have v116 : B.Cell (digits [4,6,5,7]) false 3552 := B.act (digits [17]) v115 rfl
  have v117 : B.Cell (digits [6,4,7,5]) false 3552 := B.inv v116 rfl
  have v118 : B.Cell (digits [5,6,4,7]) false 3554 := B.act (digits [5]) v117 rfl
  have v119 : B.Cell (digits [21,5,6,4,7,20]) false 3556 := B.act (digits [21]) v118 rfl
  have v120 : B.Cell (digits [21,5,2,6,3,4,7,20]) false 4192 := B.mul v67 v119 rfl
  have v121 : B.Cell (digits [20,8,21,7]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 10) * ((X 4) * ((X 10)⁻¹ * ((X 3)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c1
  have v122 : B.Cell (digits [6,20,9,21]) false 16 := B.inv v121 rfl
  have v123 : B.Cell (digits [21,6,20,9]) false 18 := B.act (digits [21]) v122 rfl
  have v124 : B.Cell (digits [21,5,2,6,3,4,20,9]) false 4210 := B.mul v120 v123 rfl
  have v125 : B.Cell (digits [18,21,5,2,6,3,4,20,9,19]) false 4212 := B.act (digits [18]) v124 rfl
  have v126 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,9,19]) false 4238 := B.mul v50 v125 rfl
  have v127 : B.Cell (digits [18,8,19,9]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 9) * ((X 4) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c14
  have v128 : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 4254 := B.mul v126 v127 rfl
  have v129 : B.Cell (digits []) false 0 := B.refl rfl
  have v130 : B.Cell (digits
        [18,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,19]) false 202 := B.act
        (digits [18]) v26 rfl
  have v131 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,3,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 244 := B.act (digits
        [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19]) v30 rfl
  have v132 : B.Cell (digits
        [18,2,19,3,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         18,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,19]) false 446 := B.mul v130 v131 rfl
  have v133 : B.Cell (digits [32,32,32,18,32,19,33,33,33,33]) false 22 := B.act (digits
        [32,32,32]) v6 rfl
  have v134 : B.Cell (digits [18,32,32,32,32,19,33,33,33,33]) false 76 := B.mul v10 v133 rfl
  have v135 : B.Cell (digits [32,32,32,32,18,32,19,33,33,33,33,33]) false 24 := B.act (digits
        [32,32,32,32]) v6 rfl
  have v136 : B.Cell (digits [18,32,32,32,32,32,19,33,33,33,33,33]) false 100 := B.mul v134
        v135 rfl
  have v137 : B.Cell (digits [32,32,32,32,32,18,32,19,33,33,33,33,33,33]) false 26 := B.act
        (digits [32,32,32,32,32]) v6 rfl
  have v138 : B.Cell (digits [18,32,32,32,32,32,32,19,33,33,33,33,33,33]) false 126 := B.mul
        v136 v137 rfl
  have v139 : B.Cell (digits [32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33]) false 28 :=
        B.act (digits [32,32,32,32,32,32]) v6 rfl
  have v140 : B.Cell (digits [18,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33]) false 154 :=
        B.mul v138 v139 rfl
  have v141 : B.Cell (digits [32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33]) false 30
        := B.act (digits [32,32,32,32,32,32,32]) v6 rfl
  have v142 : B.Cell (digits [18,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33]) false 184
        := B.mul v140 v141 rfl
  have v143 : B.Cell (digits [32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33])
        false 32 := B.act (digits [32,32,32,32,32,32,32,32]) v6 rfl
  have v144 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33])
        false 216 := B.mul v142 v143 rfl
  have v145 : B.Cell (digits
        [32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,33]) false 34 := B.act
        (digits [32,32,32,32,32,32,32,32,32]) v6 rfl
  have v146 : B.Cell (digits
        [18,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,33]) false 250 := B.mul
        v144 v145 rfl
  have v147 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 36 := B.act (digits [32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v148 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,33,
         33,33]) false 286 := B.mul v146 v147 rfl
  have v149 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 38 := B.act (digits [32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v150 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,33,
         33,33,33,33]) false 324 := B.mul v148 v149 rfl
  have v151 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 40 := B.act (digits [32,32,32,32,32,32,32,32,32,32,32,32])
        v6 rfl
  have v152 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 364 := B.mul v150 v151 rfl
  have v153 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 42 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v154 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 406 := B.mul v152 v153 rfl
  have v155 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 44 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v156 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 450 := B.mul v154 v155 rfl
  have v157 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 46 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v158 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33]) false 496 := B.mul v156 v157 rfl
  have v159 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 48 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v160 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 544 := B.mul v158 v159 rfl
  have v161 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 50 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v162 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 594 := B.mul v160 v161 rfl
  have v163 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,18,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 52 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v6 rfl
  have v164 : B.Cell (digits [18,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,19,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 646 := B.mul v162 v163
        rfl
  have v165 : B.Cell (digits [18,2,19,3]) false 1092 := B.mul v132 v164 rfl
  have v166 : B.Cell (digits [18,1,19,0]) false 106 := B.act (digits [18,1,19]) v12 rfl
  have v167 : B.Cell (digits [2,18,1,19,0,3]) false 108 := B.act (digits [2]) v166 rfl
  have v168 : B.Cell (digits [18,2,1,19,0,3]) false 1200 := B.mul v165 v167 rfl
  have v169 : B.Cell (digits [2,1,18,1,19,0,0,3]) false 110 := B.act (digits [2,1]) v166 rfl
  have v170 : B.Cell (digits [18,2,1,1,19,0,0,3]) false 1310 := B.mul v168 v169 rfl
  have v171 : B.Cell (digits [2,1,1,18,1,19,0,0,0,3]) false 112 := B.act (digits [2,1,1]) v166 rfl
  have v172 : B.Cell (digits [18,2,1,1,1,19,0,0,0,3]) false 1422 := B.mul v170 v171 rfl
  have v173 : B.Cell (digits [2,1,1,1,18,1,19,0,0,0,0,3]) false 114 := B.act (digits [2,1,1,1])
        v166 rfl
  have v174 : B.Cell (digits [18,2,1,1,1,1,19,0,0,0,0,3]) false 1536 := B.mul v172 v173 rfl
  have v175 : B.Cell (digits [2,1,1,1,1,18,1,19,0,0,0,0,0,3]) false 116 := B.act (digits
        [2,1,1,1,1]) v166 rfl
  have v176 : B.Cell (digits [18,2,1,1,1,1,1,19,0,0,0,0,0,3]) false 1652 := B.mul v174 v175 rfl
  have v177 : B.Cell (digits [2,1,1,1,1,1,18,1,19,0,0,0,0,0,0,3]) false 118 := B.act (digits
        [2,1,1,1,1,1]) v166 rfl
  have v178 : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 1770 := B.mul v176 v177 rfl
  have v179 : B.Cell (digits [2,1,1,1,1,1,1,18,0,0,0,0,0,0,3,19]) false 1770 := B.inv v178 rfl
  have v180 : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 1772 := B.act (digits
        [19]) v179 rfl
  have v181 : B.Cell (digits [2,8,3,11]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c4
  have v182 : B.Cell (digits [1,2,1,3,0,0]) false 524 := B.act (digits [1]) v96 rfl
  have v183 : B.Cell (digits [2,1,1,3,0,0]) false 1046 := B.mul v96 v182 rfl
  have v184 : B.Cell (digits [1,1,2,1,3,0,0,0]) false 526 := B.act (digits [1,1]) v96 rfl
  have v185 : B.Cell (digits [2,1,1,1,3,0,0,0]) false 1572 := B.mul v183 v184 rfl
  have v186 : B.Cell (digits [1,1,1,2,1,3,0,0,0,0]) false 528 := B.act (digits [1,1,1]) v96 rfl
  have v187 : B.Cell (digits [2,1,1,1,1,3,0,0,0,0]) false 2100 := B.mul v185 v186 rfl
  have v188 : B.Cell (digits [1,1,1,1,2,1,3,0,0,0,0,0]) false 530 := B.act (digits [1,1,1,1])
        v96 rfl
  have v189 : B.Cell (digits [2,1,1,1,1,1,3,0,0,0,0,0]) false 2630 := B.mul v187 v188 rfl
  have v190 : B.Cell (digits [1,1,1,1,1,2,1,3,0,0,0,0,0,0]) false 532 := B.act (digits
        [1,1,1,1,1]) v96 rfl
  have v191 : B.Cell (digits [2,1,1,1,1,1,1,3,0,0,0,0,0,0]) false 3162 := B.mul v189 v190 rfl
  have v192 : B.Cell (digits [1,1,1,1,1,1,2,0,0,0,0,0,0,3]) false 3162 := B.inv v191 rfl
  have v193 : B.Cell (digits [2,1,1,1,1,1,1,2,0,0,0,0,0,0,3,3]) false 3164 := B.act (digits
        [2]) v192 rfl
  have v194 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,3,0,0,0,0,0,0]) false 3174
        := B.act (digits [1,1,1,1,1,1]) v192 rfl
  have v195 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3]) false 6336
        := B.mul v194 v192 rfl
  have v196 : B.Cell (digits [2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 6340 := B.act (digits [2,2]) v195 rfl
  have v197 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3])
        false 9504 := B.mul v193 v196 rfl
  have v198 : B.Cell (digits [2,2,2]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 1) * ((X 1) * ((X 1) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c10
  have v199 : B.Cell (digits [32,32,32,32,32,32,0,0,33,33,33,33,33,33,33,33,33,33,33,33]) false
        50 := B.act (digits [32,32,32,32,32,32]) v20 rfl
  have v200 : B.Cell (digits [0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33]) false 88 := B.mul
        v20 v199 rfl
  have v201 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,0,0,0,0,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 112 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32]) v200 rfl
  have v202 : B.Cell (digits
        [0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33]) false 200 := B.mul v200 v201 rfl
  have v203 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 64 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32]) v1 rfl
  have v204 : B.Cell (digits [0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33]) false 264 := B.mul v202 v203 rfl
  have v205 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33]) false 318 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32]) v204 rfl
  have v206 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33]) false 582 := B.mul v204 v205 rfl
  have v207 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,0,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33]) false 124 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32]) v1 rfl
  have v208 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33]) false 706 := B.mul v206 v207 rfl
  have v209 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,2,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 238 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v26 rfl
  have v210 : B.Cell (digits
        [2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 438 := B.mul v26 v209 rfl
  have v211 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,2,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 276 := B.act (digits
        [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) v26 rfl
  have v212 : B.Cell (digits [2,2,2,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,
         33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]) false 714 := B.mul v210 v211
        rfl
  have v213 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,3,3,3]) false 714 := B.inv v212 rfl
  have v214 : B.Cell (digits [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
         32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]) false 730 := B.mul v213 v198 rfl
  have v215 : B.Cell (digits [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) false 1436 := B.mul v208
        v214 rfl
  have v216 : B.Cell (digits [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 1436 := B.inv v215 rfl
  have v217 : B.Cell (digits [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) false 1452 := B.mul
        v198 v216 rfl
  have v218 : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 10956 :=
        B.mul v197 v217 rfl
  have v219 : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 3174 := B.act (digits
        [0,0,0,0,0,0]) v191 rfl
  have v220 : B.Cell (digits [8,10,9,11]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c6
  have v221 : B.Cell (digits [21,5,2,8,3,11,4,20]) false 20 := B.act (digits [21,5]) v181 rfl
  have v222 : B.Cell (digits [5,10,4,27]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 2)⁻¹ * ((X 5) * ((X 2) * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c26
  have v223 : B.Cell (digits [21,5,10,4,27,20]) false 18 := B.act (digits [21]) v222 rfl
  have v224 : B.Cell (digits [21,5,2,8,3,4,27,20]) false 38 := B.mul v221 v223 rfl
  have v225 : B.Cell (digits [20,0,21,27]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 10) * ((X 0) * ((X 10)⁻¹ * ((X 13)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c2
  have v226 : B.Cell (digits [26,20,1,21]) false 16 := B.inv v225 rfl
  have v227 : B.Cell (digits [21,26,20,1]) false 18 := B.act (digits [21]) v226 rfl
  have v228 : B.Cell (digits [21,5,2,8,3,4,20,1]) false 56 := B.mul v224 v227 rfl
  have v229 : B.Cell (digits [0,21,5,2,0,3,4,20,7,1]) false 560 := B.act (digits [0]) v43 rfl
  have v230 : B.Cell (digits [21,5,2,8,0,3,4,20,7,1]) false 616 := B.mul v228 v229 rfl
  have v231 : B.Cell (digits [0,21,5,2,9,3,4,20]) false 56 := B.inv v228 rfl
  have v232 : B.Cell (digits [21,5,2,9,3,4,20,0]) false 70 := B.act (digits [21,5,2,9,3,4,20])
        v231 rfl
  have v233 : B.Cell (digits [0,6,21,5,2,9,3,4,20,0,7,1]) false 74 := B.act (digits [0,6])
        v232 rfl
  have v234 : B.Cell (digits [21,5,2,8,0,9,3,4,20,0,7,1]) false 690 := B.mul v230 v233 rfl
  have v235 : B.Cell (digits [6,21,5,2,1,3,4,20]) false 558 := B.inv v43 rfl
  have v236 : B.Cell (digits [21,5,2,1,3,4,20,6]) false 572 := B.act (digits
        [21,5,2,1,3,4,20]) v235 rfl
  have v237 : B.Cell (digits [0,6,1,21,5,2,1,3,4,20,6,0,7,1]) false 578 := B.act (digits
        [0,6,1]) v236 rfl
  have v238 : B.Cell (digits [21,5,2,8,0,9,1,3,4,20,6,0,7,1]) false 1268 := B.mul v234 v237 rfl
  have v239 : B.Cell (digits [0,6,1,7,21,5,2,0,8,1,9,3,4,20]) false 1268 := B.inv v238 rfl
  have v240 : B.Cell (digits [0,9,1,37]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 0) * ((X 4)⁻¹ * ((X 0)⁻¹ * ((X 18)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c11
  have v241 : B.Cell (digits [22,9,37]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 11) * ((X 4)⁻¹ * ((X 18)⁻¹ * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c29
  have v242 : B.Cell (digits [36,8,23]) false 16 := B.inv v241 rfl
  have v243 : B.Cell (digits [0,9,1,8,23]) false 32 := B.mul v240 v242 rfl
  have v244 : B.Cell (digits [8,0,9,1,8,23,9]) false 34 := B.act (digits [8]) v243 rfl
  have v245 : B.Cell (digits [22,9,23,8]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 11) * ((X 4)⁻¹ * ((X 11)⁻¹ * ((X 4) * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c12
  have v246 : B.Cell (digits [8,22,9,23]) false 18 := B.act (digits [8]) v245 rfl
  have v247 : B.Cell (digits [8,0,9,1,23]) false 52 := B.mul v244 v246 rfl
  have v248 : B.Cell (digits [21,5,2,8,0,9,1,23,3,4,20]) false 58 := B.act (digits [21,5,2])
        v247 rfl
  have v249 : B.Cell (digits [0,6,1,7,21,5,2,23,3,4,20]) false 1326 := B.mul v239 v248 rfl
  have v250 : B.Cell (digits [21,5,2,22,3,4,20,0,21,5,2,9,23,3,4,20]) false 70 := B.act
        (digits [21,5,2,22,3,4,20]) v231 rfl
  have v251 : B.Cell (digits [0,6,1,7,0,21,5,2,9,23,3,4,20]) false 1396 := B.mul v249 v250 rfl
  have v252 : B.Cell (digits [21,5,2,22,3,4,20,6,0,7,1]) false 1326 := B.inv v249 rfl
  have v253 : B.Cell (digits [6,0,7,1,21,5,2,22,3,4,20]) false 1334 := B.act (digits [6,0,7,1])
        v252 rfl
  have v254 : B.Cell (digits [21,5,2,22,8,3,4,20,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 1350 :=
        B.act (digits [21,5,2,22,8,3,4,20]) v253 rfl
  have v255 : B.Cell (digits [0,6,1,7,0,6,0,7,1,21,5,2,22,9,23,3,4,20]) false 2746 := B.mul
        v251 v254 rfl
  have v256 : B.Cell (digits [1,21,5,2,8,3,4,20]) false 58 := B.act (digits [1]) v228 rfl
  have v257 : B.Cell (digits [21,5,2,22,8,23,3,4,20,1,21,5,2,8,22,9,23,3,4,20]) false 76 :=
        B.act (digits [21,5,2,22,8,23,3,4,20]) v256 rfl
  have v258 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1,21,5,2,8,22,9,23,3,4,20]) false 2822 := B.mul
        v255 v257 rfl
  have v259 : B.Cell (digits [9,22,8,23]) false 16 := B.inv v245 rfl
  have v260 : B.Cell (digits [22,8,23,9]) false 18 := B.act (digits [8]) v259 rfl
  have v261 : B.Cell (digits [21,5,2,22,8,23,9,3,4,20]) false 24 := B.act (digits [21,5,2])
        v260 rfl
  have v262 : B.Cell (digits [0,6,1,7,0,6,0,7,1,1]) false 2846 := B.mul v258 v261 rfl
  have v263 : B.Cell (digits [0,0,6,1,7,1,6,0,7,1]) false 2846 := B.inv v262 rfl
  have v264 : B.Cell (digits [6,0,7,0,6,1,7,1]) false 2854 := B.act (digits [6,0,7,1]) v263 rfl
  have v265 : B.Cell (digits [21,5,2,22,3,4,20,6,21,5,2,1,23,3,4,20]) false 572 := B.act
        (digits [21,5,2,22,3,4,20]) v235 rfl
  have v266 : B.Cell (digits [0,6,1,21,5,2,1,23,3,4,20]) false 1898 := B.mul v249 v265 rfl
  have v267 : B.Cell (digits [21,5,2,22,0,3,4,20,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 1350 :=
        B.act (digits [21,5,2,22,0,3,4,20]) v253 rfl
  have v268 : B.Cell (digits [0,6,1,6,0,7,1,21,5,2,22,1,23,3,4,20]) false 3248 := B.mul v266
        v267 rfl
  have v269 : B.Cell (digits [7,21,5,2,0,3,4,20]) false 560 := B.act (digits [7]) v43 rfl
  have v270 : B.Cell (digits [21,5,2,22,0,23,3,4,20,7,21,5,2,0,22,1,23,3,4,20]) false 578 :=
        B.act (digits [21,5,2,22,0,23,3,4,20]) v269 rfl
  have v271 : B.Cell (digits [0,6,1,6,0,7,1,7,21,5,2,0,22,1,23,3,4,20]) false 3826 := B.mul
        v268 v270 rfl
  have v272 : B.Cell (digits [22,9,0,8,1]) false 32 := B.inv v243 rfl
  have v273 : B.Cell (digits [9,0,8,1,22]) false 40 := B.act (digits [9,0,8,1]) v272 rfl
  have v274 : B.Cell (digits [22,0,9,0,8,1,22,1,23]) false 44 := B.act (digits [22,0]) v273 rfl
  have v275 : B.Cell (digits [0,9,1,8,0,9,0,8,1,22,1,23]) false 76 := B.mul v243 v274 rfl
  have v276 : B.Cell (digits [22,0,23,0,9,1,8,1,9,0,8,1]) false 76 := B.inv v275 rfl
  have v277 : B.Cell (digits [3,4,20,6,21,1,5,2]) false 20 := B.act (digits [3,4]) v40 rfl
  have v278 : B.Cell (digits [3,4,0,5,1,2]) false 18 := B.act (digits [3]) v35 rfl
  have v279 : B.Cell (digits [3,4,20,6,21,5,1,2]) false 38 := B.mul v277 v278 rfl
  have v280 : B.Cell (digits [0,3,1,2]) false 518 := B.act (digits [3]) v33 rfl
  have v281 : B.Cell (digits [3,0,2,1]) false 518 := B.inv v280 rfl
  have v282 : B.Cell (digits [3,4,20,6,21,5,2,1]) false 556 := B.mul v279 v281 rfl
  have v283 : B.Cell (digits [0,3,4,20,7,21,5,2]) false 556 := B.inv v282 rfl
  have v284 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,7,17,21,5,2]) false 570 := B.act
        (digits [3,4,20,16,21,5,2]) v283 rfl
  have v285 : B.Cell (digits [3,4,20,16,6,17,1,21,5,2]) false 580 := B.act (digits [3,4,20])
        v63 rfl
  have v286 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,1,21,5,2]) false 1150 := B.mul v284
        v285 rfl
  have v287 : B.Cell (digits [3,4,20,0,21,27,5,2]) false 20 := B.act (digits [3,4]) v225 rfl
  have v288 : B.Cell (digits [26,5,11,4]) false 16 := B.inv v222 rfl
  have v289 : B.Cell (digits [3,4,26,5,11,2]) false 20 := B.act (digits [3,4]) v288 rfl
  have v290 : B.Cell (digits [3,4,20,0,21,5,11,2]) false 40 := B.mul v287 v289 rfl
  have v291 : B.Cell (digits [10,2,9,3]) false 16 := B.inv v181 rfl
  have v292 : B.Cell (digits [3,10,2,9]) false 18 := B.act (digits [3]) v291 rfl
  have v293 : B.Cell (digits [3,4,20,0,21,5,2,9]) false 58 := B.mul v290 v292 rfl
  have v294 : B.Cell (digits [3,4,20,16,21,5,2,0,3,4,20,17,21,5,2,9]) false 1208 := B.mul v286
        v293 rfl
  have v295 : B.Cell (digits [8,3,4,20,1,21,5,2]) false 58 := B.inv v293 rfl
  have v296 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,1,17,21,5,2]) false 72 := B.act
        (digits [3,4,20,16,21,5,2]) v295 rfl
  have v297 : B.Cell (digits [3,4,20,16,0,17,7,21,5,2]) false 22 := B.act (digits [3,4,20]) v57 rfl
  have v298 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,7,21,5,2]) false 94 := B.mul v296
        v297 rfl
  have v299 : B.Cell (digits [3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,1]) false 650 := B.mul v298
        v282 rfl
  have v300 : B.Cell (digits [0,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) false 650 := B.inv v299 rfl
  have v301 : B.Cell (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,0]) false 680 := B.act
        (digits [3,4,20,16,21,5,2,9,3,4,20,17,21,5,2]) v300 rfl
  have v302 : B.Cell (digits [8,3,4,20,16,21,5,2,9,3,4,20,17,21,5,2,0,9]) false 682 := B.act
        (digits [8]) v301 rfl
  have v303 : B.Cell (digits [3,4,20,16,21,5,2,0,9,3,4,20,17,21,5,2,0,9]) false 1890 := B.mul
        v294 v302 rfl
  have v304 : B.Cell (digits [8,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) false 1208 := B.inv v294 rfl
  have v305 : B.Cell (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,8]) false 1238 := B.act
        (digits [3,4,20,16,21,5,2,1,3,4,20,17,21,5,2]) v304 rfl
  have v306 : B.Cell (digits [8,1,3,4,20,16,21,5,2,1,3,4,20,17,21,5,2,8,0,9]) false 1242 :=
        B.act (digits [8,1]) v305 rfl
  have v307 : B.Cell (digits [3,4,20,16,21,5,2,0,9,1,3,4,20,17,21,5,2,8,0,9]) false 3132 :=
        B.mul v303 v306 rfl
  have v308 : B.Cell (digits [8,1,9,3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,1,8,0,9]) false 656 :=
        B.act (digits [8,1,9]) v299 rfl
  have v309 : B.Cell (digits [3,4,20,16,21,5,2,0,9,1,8,3,4,20,17,21,5,2,1,8,0,9]) false 3788 :=
        B.mul v307 v308 rfl
  have v310 : B.Cell (digits [8,1,9,0,3,4,20,16,21,5,2,9,0,8,1,3,4,20,17,21,5,2]) false 3788 :=
        B.inv v309 rfl
  have v311 : B.Cell (digits [3,4,20,16,21,5,2,9,0,8,1,3,4,20,17,21,5,2,8,1,9,0]) false 3824 :=
        B.act (digits [3,4,20,16,21,5,2,9,0,8,1,3,4,20,17,21,5,2]) v310 rfl
  have v312 : B.Cell (digits [8,1,9,3,4,20,16,21,5,2,9,0,8,1,3,4,20,17,21,5,2,8,1,9,0,8,0,9])
        false 3830 := B.act (digits [8,1,9]) v311 rfl
  have v313 : B.Cell (digits [3,4,20,16,21,5,2,0,9,1,9,0,8,1,3,4,20,17,21,5,2,8,1,9,0,8,0,9])
        false 6962 := B.mul v307 v312 rfl
  have v314 : B.Cell (digits
        [8,1,9,1,8,0,9,3,4,20,16,21,5,2,8,3,4,20,17,21,5,2,1,8,1,9,0,8,0,9]) false 664 :=
        B.act (digits [8,1,9,1,8,0,9]) v299 rfl
  have v315 : B.Cell (digits
        [3,4,20,16,21,5,2,0,9,1,9,0,8,1,8,3,4,20,17,21,5,2,1,8,1,9,0,8,0,9]) false 7626 :=
        B.mul v313 v314 rfl
  have v316 : B.Cell (digits
        [8,1,9,1,8,0,9,0,3,4,20,16,21,5,2,9,0,9,1,8,0,8,1,3,4,20,17,21,5,2]) false 7626 :=
        B.inv v315 rfl
  have v317 : B.Cell (digits [22,9,9,0,8,1,22,8,23]) false 44 := B.act (digits [22,9]) v273 rfl
  have v318 : B.Cell (digits [0,9,1,9,0,8,1,22,8,23]) false 76 := B.mul v243 v317 rfl
  have v319 : B.Cell (digits [0,9,1,9,0,8,1,8]) false 92 := B.mul v318 v245 rfl
  have v320 : B.Cell (digits [3,4,20,16,21,5,2,0,9,1,9,0,8,1,8,3,4,20,17,21,5,2]) false 106 :=
        B.act (digits [3,4,20,16,21,5,2]) v319 rfl
  have v321 : B.Cell (digits [8,1,9,1,8,0,9,0]) false 7732 := B.mul v316 v320 rfl
  have v322 : B.Cell (digits [1,8,1,9,0,8,0,9]) false 7732 := B.inv v321 rfl
  have v323 : B.Cell (digits [9,0,8,0,9,1,8,1]) false 7738 := B.act (digits [0,9,0]) v322 rfl
  have v324 : B.Cell (digits [0,9,0,8,1,9,1,8]) false 7738 := B.inv v323 rfl
  have v325 : B.Cell (digits [0,9,1,8,0,9,0,8,1,1]) false 7746 := B.act (digits [0,9,1,8])
        v324 rfl
  have v326 : B.Cell (digits [22,0,23,1]) false 7822 := B.mul v276 v325 rfl
  have v327 : B.Cell (digits [21,5,2,22,0,23,1,3,4,20]) false 7828 := B.act (digits [21,5,2])
        v326 rfl
  have v328 : B.Cell (digits [0,6,1,6,0,7,1,7]) false 11654 := B.mul v271 v327 rfl
  have v329 : B.Cell (digits [14,16,4,17]) false 22 := B.inv v72 rfl
  have v330 : B.Cell (digits [16,14,16,4,17,17]) false 24 := B.act (digits [16]) v329 rfl
  have v331 : B.Cell (digits [2,5,17,17,2,4,3]) false 24 := B.act (digits [2,5]) v53 rfl
  have v332 : B.Cell (digits [16,16,5,17,17,2,4,3]) false 40 := B.mul v51 v331 rfl
  have v333 : B.Cell (digits [16,14,17,2,4,3]) false 64 := B.mul v330 v332 rfl
  have v334 : B.Cell (digits [16,14,17,12]) false 86 := B.mul v333 v92 rfl
  have v335 : B.Cell (digits [15,16,14,17,12,14]) false 88 := B.act (digits [15]) v334 rfl
  have v336 : B.Cell (digits [16,4,14,17,12,14]) false 104 := B.mul v68 v335 rfl
  have v337 : B.Cell (digits [15,13,16,5,17,15,12,14]) false 26 := B.act (digits [15,13]) v72 rfl
  have v338 : B.Cell (digits [16,4,14,5,17,15,12,14]) false 130 := B.mul v336 v337 rfl
  have v339 : B.Cell (digits [13,16,15,17]) false 86 := B.inv v334 rfl
  have v340 : B.Cell (digits [16,15,17,13]) false 92 := B.act (digits [16,15,17]) v339 rfl
  have v341 : B.Cell (digits [15,13,14,16,15,17,13,15,12,14]) false 98 := B.act (digits
        [15,13,14]) v340 rfl
  have v342 : B.Cell (digits [16,4,14,5,15,17,13,15,12,14]) false 228 := B.mul v338 v341 rfl
  have v343 : B.Cell (digits [14,12,15,13]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 7) * ((X 6) * ((X 7)⁻¹ * ((X 6)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c21
  have v344 : B.Cell (digits [15,13,14,12]) false 20 := B.act (digits [15,13]) v343 rfl
  have v345 : B.Cell (digits [16,4,14,5,15,17]) false 248 := B.mul v342 v344 rfl
  have v346 : B.Cell (digits [4,14,5,15]) false 250 := B.act (digits [17]) v345 rfl
  have v347 : B.Cell (digits [15,4,14,5]) false 252 := B.act (digits [15]) v346 rfl
  have v348 : B.Cell (digits [16,12,2,5,3,17]) false 18 := B.act (digits [16]) v91 rfl
  have v349 : B.Cell (digits [16,2,17,17,17]) false 18 := B.act (digits [16]) v52 rfl
  have v350 : B.Cell (digits [16,2,17,3]) false 34 := B.mul v349 v51 rfl
  have v351 : B.Cell (digits [2,16,3,17]) false 34 := B.inv v350 rfl
  have v352 : B.Cell (digits [3,17,2,16]) false 38 := B.act (digits [3,17]) v351 rfl
  have v353 : B.Cell (digits [2,16,4,3,17,2,16,5,17,3]) false 44 := B.act (digits [2,16,4])
        v352 rfl
  have v354 : B.Cell (digits [16,2,4,3,17,2,16,5,17,3]) false 78 := B.mul v350 v353 rfl
  have v355 : B.Cell (digits [16,12,17,2,16,5,17,3]) false 96 := B.mul v348 v354 rfl
  have v356 : B.Cell (digits [2,16,4,17,14,3]) false 18 := B.act (digits [2]) v68 rfl
  have v357 : B.Cell (digits [16,12,17,2,14,3]) false 114 := B.mul v355 v356 rfl
  have v358 : B.Cell (digits [15,16,12,17,2,14,3,14]) false 116 := B.act (digits [15]) v357 rfl
  have v359 : B.Cell (digits [16,4,12,17,2,14,3,14]) false 132 := B.mul v68 v358 rfl
  have v360 : B.Cell (digits [15,2,15,3,16,5,17,15,2,14,3,14]) false 30 := B.act (digits
        [15,2,15,3]) v72 rfl
  have v361 : B.Cell (digits [16,4,12,5,17,15,2,14,3,14]) false 162 := B.mul v359 v360 rfl
  have v362 : B.Cell (digits [2,15,3,16,13,17]) false 114 := B.inv v357 rfl
  have v363 : B.Cell (digits [16,13,17,2,15,3]) false 120 := B.act (digits [16,13,17]) v362 rfl
  have v364 : B.Cell (digits [15,2,15,3,14,16,13,17,2,15,3,15,2,14,3,14]) false 130 := B.act
        (digits [15,2,15,3,14]) v363 rfl
  have v365 : B.Cell (digits [16,4,12,5,13,17,2,15,3,15,2,14,3,14]) false 292 := B.mul v361
        v364 rfl
  have v366 : B.Cell (digits [15,2,15,3,14,2,14,3,16,12,4,13,5,17]) false 292 := B.inv v365 rfl
  have v367 : B.Cell (digits [16,4,12,5,13,15,17]) false 34 := B.act (digits [16]) v82 rfl
  have v368 : B.Cell (digits [15,2,15,3,14,2,14,3,16,15,17]) false 326 := B.mul v366 v367 rfl
  have v369 : B.Cell (digits [15,2,15,3,14,2,14,3,12]) false 412 := B.mul v368 v334 rfl
  have v370 : B.Cell (digits [2,15,3,14,2,14,3,12,15]) false 414 := B.act (digits [14]) v369 rfl
  have v371 : B.Cell (digits [14,2,14,3,12,15,2,15,3]) false 420 := B.act (digits [2,14,3])
        v370 rfl
  have v372 : B.Cell (digits [13,16,12,17,2,14,3,12]) false 116 := B.act (digits [13]) v357 rfl
  have v373 : B.Cell (digits [16,14,12,17,2,14,3,12]) false 202 := B.mul v334 v372 rfl
  have v374 : B.Cell (digits [13,2,15,3,16,15,17,13,2,14,3,12]) false 100 := B.act (digits
        [13,2,15,3]) v340 rfl
  have v375 : B.Cell (digits [16,14,12,15,17,13,2,14,3,12]) false 302 := B.mul v373 v374 rfl
  have v376 : B.Cell (digits [13,2,15,3,12,16,13,17,2,15,3,13,2,14,3,12]) false 130 := B.act
        (digits [13,2,15,3,12]) v363 rfl
  have v377 : B.Cell (digits [16,14,12,15,13,17,2,15,3,13,2,14,3,12]) false 432 := B.mul v375
        v376 rfl
  have v378 : B.Cell (digits [13,2,15,3,12,2,14,3,16,12,14,13,15,17]) false 432 := B.inv v377 rfl
  have v379 : B.Cell (digits [16,14,12,15,13,17]) false 18 := B.act (digits [16]) v343 rfl
  have v380 : B.Cell (digits [13,2,15,3,12,2,14,3]) false 450 := B.mul v378 v379 rfl
  have v381 : B.Cell (digits [2,15,3,13,2,14,3,12]) false 450 := B.inv v380 rfl
  have v382 : B.Cell (digits [2,14,3,12,2,15,3,13]) false 458 := B.act (digits [2,14,3,12])
        v381 rfl
  have v383 : B.Cell (digits [12,2,14,3,13,2,15,3]) false 458 := B.inv v382 rfl
  have v384 : B.Cell (digits [2,14,3,13,2,15,3,12]) false 472 := B.act (digits
        [2,14,3,13,2,15,3]) v383 rfl
  have v385 : B.Cell (digits [2,14,3,14,13,2,15,3,12,2,14,3,15,2,15,3]) false 486 := B.act
        (digits [2,14,3,14,2,15,3]) v384 rfl
  have v386 : B.Cell (digits [14,12,2,14,3,15,2,15,3]) false 906 := B.mul v371 v385 rfl
  have v387 : B.Cell (digits [2,14,3,14,2,15,3,13,15]) false 906 := B.inv v386 rfl
  have v388 : B.Cell (digits [2,14,3,14,2,15,3,39]) false 922 := B.mul v387 v80 rfl
  have v389 : B.Cell (digits [12,14,13,15]) false 16 := B.inv v343 rfl
  have v390 : B.Cell (digits [4,8,5,9]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c22
  have v391 : B.Cell (digits [12,8,13,9]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c23
  have v392 : B.Cell (digits [8,18,9,19]) false 16 := B.inv v127 rfl
  have v393 : B.Cell (digits [19,8,18,9]) false 18 := B.act (digits [19]) v392 rfl
  have v394 : B.Cell (digits [18,21,5,2,19,8,18,9,3,4,20,19]) false 26 := B.act (digits
        [18,21,5,2]) v393 rfl
  have v395 : B.Cell (digits [18,21,5,2,8,3,4,20,1,19]) false 58 := B.act (digits [18]) v228 rfl
  have v396 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,1,19]) false 84 := B.mul v394 v395 rfl
  have v397 : B.Cell (digits [18,21,5,2,19,8,18,3,4,20,19,1]) false 184 := B.mul v396 v11 rfl
  have v398 : B.Cell (digits [0,18,21,5,2,19,0,18,3,4,20,19,7,1]) false 688 := B.act (digits
        [0]) v47 rfl
  have v399 : B.Cell (digits [18,21,5,2,19,8,0,18,3,4,20,19,7,1]) false 872 := B.mul v397 v398 rfl
  have v400 : B.Cell (digits [0,18,21,5,2,19,9,18,3,4,20,19]) false 184 := B.inv v397 rfl
  have v401 : B.Cell (digits [18,21,5,2,19,9,18,3,4,20,19,0]) false 206 := B.act (digits
        [18,21,5,2,19,9,18,3,4,20,19]) v400 rfl
  have v402 : B.Cell (digits [0,6,18,21,5,2,19,9,18,3,4,20,19,0,7,1]) false 210 := B.act
        (digits [0,6]) v401 rfl
  have v403 : B.Cell (digits [18,21,5,2,19,8,0,9,18,3,4,20,19,0,7,1]) false 1082 := B.mul v399
        v402 rfl
  have v404 : B.Cell (digits [6,18,21,5,2,19,1,18,3,4,20,19]) false 686 := B.inv v47 rfl
  have v405 : B.Cell (digits [18,21,5,2,19,1,18,3,4,20,19,6]) false 708 := B.act (digits
        [18,21,5,2,19,1,18,3,4,20,19]) v404 rfl
  have v406 : B.Cell (digits [0,6,1,18,21,5,2,19,1,18,3,4,20,19,6,0,7,1]) false 714 := B.act
        (digits [0,6,1]) v405 rfl
  have v407 : B.Cell (digits [18,21,5,2,19,8,0,9,1,18,3,4,20,19,6,0,7,1]) false 1796 := B.mul
        v403 v406 rfl
  have v408 : B.Cell (digits [0,6,1,7,18,21,5,2,19,0,8,1,9,18,3,4,20,19]) false 1796 := B.inv
        v407 rfl
  have v409 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,0,8,1,9]) false 1806 := B.act
        (digits [18,3,4,20,19]) v408 rfl
  have v410 : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 1858 := B.mul v409
        v247 rfl
  have v411 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,0,8,1,9]) false 1274 := B.act (digits
        [3,4,20]) v239 rfl
  have v412 : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 1326 := B.mul v411 v247 rfl
  have v413 : B.Cell (digits [4,26,5,11]) false 18 := B.act (digits [4]) v288 rfl
  have v414 : B.Cell (digits [6,4,26,5,11,7]) false 20 := B.act (digits [6]) v413 rfl
  have v415 : B.Cell (digits [4,6,26,5,11,7]) false 3572 := B.mul v116 v414 rfl
  have v416 : B.Cell (digits [4,7,5,6]) false 3558 := B.act (digits [4,7,5]) v117 rfl
  have v417 : B.Cell (digits [6,10,4,7,5,6,11,7]) false 3562 := B.act (digits [6,10]) v416 rfl
  have v418 : B.Cell (digits [4,6,26,7,5,6,11,7]) false 7134 := B.mul v415 v417 rfl
  have v419 : B.Cell (digits [10,4,27,5]) false 18 := B.inv v413 rfl
  have v420 : B.Cell (digits [4,27,5,10]) false 24 := B.act (digits [4,27,5]) v419 rfl
  have v421 : B.Cell (digits [6,10,7,4,27,5,10,6,11,7]) false 30 := B.act (digits [6,10,7])
        v420 rfl
  have v422 : B.Cell (digits [4,6,26,7,27,5,10,6,11,7]) false 7164 := B.mul v418 v421 rfl
  have v423 : B.Cell (digits [6,10,7,11,4,26,6,27,7,5]) false 7164 := B.inv v422 rfl
  have v424 : B.Cell (digits [6,20,0,21,27,7]) false 18 := B.act (digits [6]) v225 rfl
  have v425 : B.Cell (digits [20,8,0,21,27,7]) false 34 := B.mul v121 v424 rfl
  have v426 : B.Cell (digits [20,9,21,6]) false 22 := B.act (digits [20,9,21]) v122 rfl
  have v427 : B.Cell (digits [6,26,20,9,21,6,27,7]) false 26 := B.act (digits [6,26]) v426 rfl
  have v428 : B.Cell (digits [20,8,0,9,21,6,27,7]) false 60 := B.mul v425 v427 rfl
  have v429 : B.Cell (digits [20,1,21,26]) false 22 := B.act (digits [20,1,21]) v226 rfl
  have v430 : B.Cell (digits [6,26,7,20,1,21,26,6,27,7]) false 28 := B.act (digits [6,26,7])
        v429 rfl
  have v431 : B.Cell (digits [20,8,0,9,1,21,26,6,27,7]) false 88 := B.mul v428 v430 rfl
  have v432 : B.Cell (digits [6,26,7,27,20,0,8,1,9,21]) false 88 := B.inv v431 rfl
  have v433 : B.Cell (digits [20,8,0,9,1,23,21]) false 54 := B.act (digits [20]) v247 rfl
  have v434 : B.Cell (digits [6,26,7,27,20,23,21]) false 142 := B.mul v432 v433 rfl
  have v435 : B.Cell (digits [20,22,21,25]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 10) * ((X 11) * ((X 10)⁻¹ * ((X 12)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c15
  have v436 : B.Cell (digits [6,26,7,27,25]) false 158 := B.mul v434 v435 rfl
  have v437 : B.Cell (digits [4,6,26,7,27,25,5]) false 160 := B.act (digits [4]) v436 rfl
  have v438 : B.Cell (digits [6,10,7,11,4,25,5]) false 7324 := B.mul v423 v437 rfl
  have v439 : B.Cell (digits [22,0,8,1,9]) false 52 := B.inv v247 rfl
  have v440 : B.Cell (digits [4,22,0,8,1,9,5]) false 54 := B.act (digits [4]) v439 rfl
  have v441 : B.Cell (digits [8,4,0,5,1,9]) false 18 := B.act (digits [8]) v35 rfl
  have v442 : B.Cell (digits [4,8,0,5,1,9]) false 34 := B.mul v390 v441 rfl
  have v443 : B.Cell (digits [8,4,9,5]) false 16 := B.inv v390 rfl
  have v444 : B.Cell (digits [4,9,5,8]) false 22 := B.act (digits [4,9,5]) v443 rfl
  have v445 : B.Cell (digits [8,0,4,9,5,8,1,9]) false 26 := B.act (digits [8,0]) v444 rfl
  have v446 : B.Cell (digits [4,8,0,9,5,8,1,9]) false 60 := B.mul v442 v445 rfl
  have v447 : B.Cell (digits [4,1,5,0]) false 22 := B.act (digits [4,1,5]) v36 rfl
  have v448 : B.Cell (digits [8,0,9,4,1,5,0,8,1,9]) false 28 := B.act (digits [8,0,9]) v447 rfl
  have v449 : B.Cell (digits [4,8,0,9,1,5,0,8,1,9]) false 88 := B.mul v446 v448 rfl
  have v450 : B.Cell (digits [4,22,5,0,8,1,9]) false 142 := B.mul v440 v449 rfl
  have v451 : B.Cell (digits [4,22,5,23]) false 194 := B.mul v450 v247 rfl
  have v452 : B.Cell (digits [22,4,23,5]) false 194 := B.inv v451 rfl
  have v453 : B.Cell (digits [23,4,22,5]) false 196 := B.act (digits [23]) v451 rfl
  have v454 : B.Cell (digits [4,22,24,5,23,4,22,25,23,5]) false 204 := B.act (digits
        [4,22,24,5]) v453 rfl
  have v455 : B.Cell (digits [22,4,24,5,23,4,22,25,23,5]) false 398 := B.mul v452 v454 rfl
  have v456 : B.Cell (digits [23,25,11,29]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 11)⁻¹ * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 14)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c24
  have v457 : B.Cell (digits [28,22,24]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 14) * ((X 11) * ((X 12) * (1)))) 1
    simpa only [mul_assoc, mul_one] using h.c25
  have v458 : B.Cell (digits [23,25,11,22,24]) false 32 := B.mul v456 v457 rfl
  have v459 : B.Cell (digits [22,24,23,25,11]) false 36 := B.act (digits [22,24]) v458 rfl
  have v460 : B.Cell (digits [4,22,24,23,25,11,5]) false 38 := B.act (digits [4]) v459 rfl
  have v461 : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 436 := B.mul v455 v460 rfl
  have v462 : B.Cell (digits [5,11,4,26]) false 22 := B.act (digits [5,11,4]) v288 rfl
  have v463 : B.Cell (digits [26,18,5,11,4,26,19,27]) false 26 := B.act (digits [26,18]) v462 rfl
  have v464 : B.Cell (digits [5,10,4,18,5,11,4,26,19,27]) false 42 := B.mul v222 v463 rfl
  have v465 : B.Cell (digits [26,18,27,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false 50 :=
        B.act (digits [26,18,27,19]) v464 rfl
  have v466 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,26,19,27,18,26,19,27]) false
        92 := B.mul v464 v465 rfl
  have v467 : B.Cell (digits [26,18,27,31]) false 16 := by
    apply (good _ _).mpr
    change R 16 ((X 13) * ((X 9) * ((X 13)⁻¹ * ((X 15)⁻¹ * (1))))) 1
    simpa only [mul_assoc, mul_one] using h.c27
  have v468 : B.Cell (digits [30,19,26,18,27,31,18,31]) false 20 := B.act (digits [30,19]) v467 rfl
  have v469 : B.Cell (digits [26,18,27,19,26,18,27,31,18,31]) false 36 := B.mul v467 v468 rfl
  have v470 : B.Cell (digits [30,19,30,19]) true 16 := by
    apply (odd _ _).mpr
    change R 16 ((X 15) * ((X 9)⁻¹ * ((X 15) * ((X 9)⁻¹ * (1))))) j
    simpa only [mul_assoc, mul_one] using h.c28
  have v471 : B.Cell (digits [26,18,27,19,26,18,27,19]) true 52 := B.mul v469 v470 rfl
  have v472 : B.Cell (digits [5,10,4,18,5,11,4,19,5,10,4,18,5,11,4,19]) true 144 := B.mul v466
        v471 rfl
  have v473 : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 146 := B.act
        (digits [4]) v472 rfl
  have v474 : B.Cell (digits [4,18,5,10,4,19,5,11,4,18,5,10,4,19,5,11]) true 146 := B.inv v473 rfl
  have v475 : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 156 := B.act
        (digits [10,4,19,5,11]) v474 rfl
  have v476 : B.Cell (digits [15,4,12,5,13]) false 34 := B.act (digits [15]) v82 rfl
  have v477 : B.Cell (digits [38,15,13]) false 32 := B.mul v81 v343 rfl
  have v478 : B.Cell (digits [12,14,39]) false 32 := B.inv v477 rfl
  have v479 : B.Cell (digits [18,3,4,20,3,4,20,0,19,1,18,21,5,2,21,5,2,19]) false 116 := B.act
        (digits [18,3,4,20,3,4,20,19]) v11 rfl
  have v480 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,19,9]) false 194 := B.act (digits
        [18,3,4,20,19]) v400 rfl
  have v481 : B.Cell (digits [8,18,21,5,2,19,7,18,3,4,20,19]) false 4254 := B.inv v128 rfl
  have v482 : B.Cell (digits [18,3,4,20,19,0,18,21,5,2,21,5,2,19,7,18,3,4,20,19]) false 4448
        := B.mul v480 v481 rfl
  have v483 : B.Cell (digits [18,3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,19,7]) false 4458 :=
        B.act (digits [18,3,4,20,19]) v482 rfl
  have v484 : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 4574 := B.mul v479
        v483 rfl
  have v485 : B.Cell (digits [3,4,20,3,4,20,19,0,18,1,21,5,2,21,5,2]) false 114 := B.act
        (digits [3,4,20,3,4,20]) v13 rfl
  have v486 : B.Cell (digits [8,21,5,2,7,3,4,20]) false 4210 := B.inv v124 rfl
  have v487 : B.Cell (digits [3,4,20,0,21,5,2,21,5,2,7,3,4,20]) false 4268 := B.mul v293 v486 rfl
  have v488 : B.Cell (digits [3,4,20,3,4,20,0,21,5,2,21,5,2,7]) false 4274 := B.act (digits
        [3,4,20]) v487 rfl
  have v489 : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 4388 := B.mul v485
        v488 rfl
  have v490 : B.Cell (digits [18,3,4,20,3,4,20,6,19,7,18,21,5,2,21,5,2,19]) false 32 := B.act
        (digits [18,3,4,20,3,4,20,19]) v46 rfl
  have v491 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,19,1]) false 696 := B.act (digits
        [18,3,4,20,19]) v404 rfl
  have v492 : B.Cell (digits [18,3,4,20,19,6,18,21,5,2,21,5,2,19,9,18,3,4,20,19]) false 880 :=
        B.mul v491 v400 rfl
  have v493 : B.Cell (digits [18,3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,19,9]) false 890 := B.act
        (digits [18,3,4,20,19]) v492 rfl
  have v494 : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 922 := B.mul v490
        v493 rfl
  have v495 : B.Cell (digits [3,4,20,3,4,20,19,6,18,7,21,5,2,21,5,2]) false 30 := B.act (digits
        [3,4,20,3,4,20]) v49 rfl
  have v496 : B.Cell (digits [3,4,20,6,21,5,2,21,5,2,9,3,4,20]) false 612 := B.mul v282 v231 rfl
  have v497 : B.Cell (digits [3,4,20,3,4,20,6,21,5,2,21,5,2,9]) false 618 := B.act (digits
        [3,4,20]) v496 rfl
  have v498 : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 648 := B.mul v495
        v497 rfl
  have v499 : B.Cell (digits [0,18,6,19,7,1]) false 18 := B.act (digits [0]) v46 rfl
  have v500 : B.Cell (digits [18,0,6,19,7,1]) false 118 := B.mul v11 v499 rfl
  have v501 : B.Cell (digits [0,6,18,1,19,0,7,1]) false 110 := B.act (digits [0,6]) v166 rfl
  have v502 : B.Cell (digits [18,0,6,1,19,0,7,1]) false 228 := B.mul v500 v501 rfl
  have v503 : B.Cell (digits [18,7,19,6]) false 22 := B.act (digits [18,7,19]) v48 rfl
  have v504 : B.Cell (digits [0,6,1,18,7,19,6,0,7,1]) false 28 := B.act (digits [0,6,1]) v503 rfl
  have v505 : B.Cell (digits [18,0,6,1,7,19,6,0,7,1]) false 256 := B.mul v502 v504 rfl
  have v506 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,19,6,0,7,1,18,3,4,20,3,4,20,19]) false
        272 := B.act (digits [18,21,5,2,21,5,2,19]) v505 rfl
  have v507 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,19,7,18,3,4,20,19]) false 696 :=
        B.act (digits [18,21,5,2,19]) v47 rfl
  have v508 : B.Cell (digits [18,21,5,2,21,5,2,19,0,18,3,4,20,3,4,20,19,9]) false 4950 :=
        B.mul v507 v128 rfl
  have v509 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,19,9,18,3,4,20,19]) false 4264 :=
        B.act (digits [18,21,5,2,19]) v128 rfl
  have v510 : B.Cell (digits [18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1]) false 4448 :=
        B.mul v509 v397 rfl
  have v511 : B.Cell (digits [8,18,21,5,2,21,5,2,19,6,18,3,4,20,3,4,20,19,1,9]) false 4450 :=
        B.act (digits [8]) v510 rfl
  have v512 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,18,3,4,20,3,4,20,19,1,9]) false 9400 :=
        B.mul v508 v511 rfl
  have v513 : B.Cell (digits [8,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) false 4950 :=
        B.inv v508 rfl
  have v514 : B.Cell (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8]) false 4984 :=
        B.act (digits [18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19]) v513 rfl
  have v515 : B.Cell (digits [8,0,18,21,5,2,21,5,2,19,1,18,3,4,20,3,4,20,19,8,1,9]) false 4988
        := B.act (digits [8,0]) v514 rfl
  have v516 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,18,3,4,20,3,4,20,19,8,1,9]) false 14388
        := B.mul v512 v515 rfl
  have v517 : B.Cell (digits [0,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) false 4448 :=
        B.inv v510 rfl
  have v518 : B.Cell (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0]) false 4482 :=
        B.act (digits [18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19]) v517 rfl
  have v519 : B.Cell (digits [8,0,9,18,21,5,2,21,5,2,19,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        4488 := B.act (digits [8,0,9]) v518 rfl
  have v520 : B.Cell (digits [18,21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,19,0,8,1,9]) false
        18876 := B.mul v516 v519 rfl
  have v521 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,0,8,1,9]) false 19148
        := B.mul v506 v520 rfl
  have v522 : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 19200 :=
        B.mul v521 v247 rfl
  have v523 : B.Cell (digits [0,19,6,18,7,1]) false 20 := B.act (digits [0]) v49 rfl
  have v524 : B.Cell (digits [19,0,6,18,7,1]) false 122 := B.mul v13 v523 rfl
  have v525 : B.Cell (digits [0,19,1,18]) false 102 := B.inv v13 rfl
  have v526 : B.Cell (digits [19,1,18,0]) false 108 := B.act (digits [19,1,18]) v525 rfl
  have v527 : B.Cell (digits [0,6,19,1,18,0,7,1]) false 112 := B.act (digits [0,6]) v526 rfl
  have v528 : B.Cell (digits [19,0,6,1,18,0,7,1]) false 234 := B.mul v524 v527 rfl
  have v529 : B.Cell (digits [6,19,7,18]) false 18 := B.inv v49 rfl
  have v530 : B.Cell (digits [19,7,18,6]) false 24 := B.act (digits [19,7,18]) v529 rfl
  have v531 : B.Cell (digits [0,6,1,19,7,18,6,0,7,1]) false 30 := B.act (digits [0,6,1]) v530 rfl
  have v532 : B.Cell (digits [19,0,6,1,7,18,6,0,7,1]) false 264 := B.mul v528 v531 rfl
  have v533 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,6,0,7,1,3,4,20,3,4,20]) false 276 :=
        B.act (digits [21,5,2,21,5,2]) v532 rfl
  have v534 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,7,3,4,20]) false 564 := B.act (digits
        [21,5,2]) v43 rfl
  have v535 : B.Cell (digits [21,5,2,21,5,2,0,3,4,20,3,4,20,9]) false 4774 := B.mul v534 v124 rfl
  have v536 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,9,3,4,20]) false 4216 := B.act (digits
        [21,5,2]) v124 rfl
  have v537 : B.Cell (digits [21,5,2,21,5,2,6,3,4,20,3,4,20,1]) false 4272 := B.mul v536 v228 rfl
  have v538 : B.Cell (digits [8,21,5,2,21,5,2,6,3,4,20,3,4,20,1,9]) false 4274 := B.act (digits
        [8]) v537 rfl
  have v539 : B.Cell (digits [21,5,2,21,5,2,0,6,3,4,20,3,4,20,1,9]) false 9048 := B.mul v535
        v538 rfl
  have v540 : B.Cell (digits [8,21,5,2,21,5,2,1,3,4,20,3,4,20]) false 4774 := B.inv v535 rfl
  have v541 : B.Cell (digits [21,5,2,21,5,2,1,3,4,20,3,4,20,8]) false 4800 := B.act (digits
        [21,5,2,21,5,2,1,3,4,20,3,4,20]) v540 rfl
  have v542 : B.Cell (digits [8,0,21,5,2,21,5,2,1,3,4,20,3,4,20,8,1,9]) false 4804 := B.act
        (digits [8,0]) v541 rfl
  have v543 : B.Cell (digits [21,5,2,21,5,2,0,6,1,3,4,20,3,4,20,8,1,9]) false 13852 := B.mul
        v539 v542 rfl
  have v544 : B.Cell (digits [0,21,5,2,21,5,2,7,3,4,20,3,4,20]) false 4272 := B.inv v537 rfl
  have v545 : B.Cell (digits [21,5,2,21,5,2,7,3,4,20,3,4,20,0]) false 4298 := B.act (digits
        [21,5,2,21,5,2,7,3,4,20,3,4,20]) v544 rfl
  have v546 : B.Cell (digits [8,0,9,21,5,2,21,5,2,7,3,4,20,3,4,20,0,8,1,9]) false 4304 := B.act
        (digits [8,0,9]) v545 rfl
  have v547 : B.Cell (digits [21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,0,8,1,9]) false 18156 :=
        B.mul v543 v546 rfl
  have v548 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,0,8,1,9]) false 18432
        := B.mul v533 v547 rfl
  have v549 : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 18484 :=
        B.mul v548 v247 rfl
  refine ⟨?_, ?_⟩
  · constructor
    · have b : B.Cell (digits [18,21,5,2,19,0,18,3,4,20,19,7]) false 19200 :=
        B.rest v47 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ * (1))))))))))))) 1 at v
      change R 19200 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 0)) * ((X 9) * (X 10)⁻¹ *
          (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 9)⁻¹ * ((X 0) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,0,3,4,20,7]) false 19200 :=
        B.rest v43 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 19200 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 3))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          3))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 0) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,21,5,2,19,6,18,3,4,20,19,9]) false 19200 :=
        B.rest v128 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ * (1))))))))))))) 1 at v
      change R 19200 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X
          10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 3)) * ((X 9) * (X 10)⁻¹ *
          (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 4))⁻¹) = ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) *
          ((X 9)⁻¹ * ((X 3) * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [21,5,2,6,3,4,20,9]) false 19200 :=
        B.rest v124 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          4)⁻¹ * (1))))))))) 1 at v
      change R 19200 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 4))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          4))⁻¹) = ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X
          4)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X
          2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ *
          (X 1))⁻¹ * ((X 9))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X
          1) * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) *
          (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,2,1,1,1,1,1,1,19,0,0,0,0,0,0,3]) false 19200 :=
        B.rest v178 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 19200 (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹) * ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹)⁻¹) 1
      have hw : (((X 9)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) *
          ((X 9))⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹) =
          ((X 9) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          9)⁻¹ * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [19,2,1,1,1,1,1,1,18,0,0,0,0,0,0,3]) false 19200 :=
        B.rest v180 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 19200 (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹) * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X
          0)⁻¹)⁻¹) 1
      have hw : (((X 9)⁻¹) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)
          * ((X 9)⁻¹)⁻¹ * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹)⁻¹)
          = ((X 9)⁻¹ * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 9) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,8,3,11]) false 19200 :=
        B.rest v181 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,8,3,11]) false 19200 :=
        B.rest v181 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 19200 :=
        B.rest v88 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 19200 :=
        B.rest v88 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 19200 :=
        B.rest v218 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
          0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          (1))))))))))))))))))))))) 1 at v
      change R 19200 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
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
    · have b : B.Cell (digits [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1]) false 19200 :=
        B.rest v218 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1) * ((X
          0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ *
          (1))))))))))))))))))))))) 1 at v
      change R 19200 (((X 1) * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X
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
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
      have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) 1
      have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 19200 :=
        B.rest v219 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
          at v
      change R 19200 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
      have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
          * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,0,0,0,0,0,2,1,1,1,1,1,1,3]) false 19200 :=
        B.rest v219 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ *
          ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) 1
          at v
      change R 19200 (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X
          0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) 1
      have hw : (((X 0) * (X 0) * (X 0)) * ((X 0) * (X 0) * (X 0)) * ((X 1) * (X 0)⁻¹ * (X 0)⁻¹ *
          (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹) * ((X 1))⁻¹) = ((X 0) * ((X 0) * ((X 0) * ((X 0)
          * ((X 0) * ((X 0) * ((X 1) * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X 0)⁻¹ * ((X
          0)⁻¹ * ((X 1)⁻¹ * (1))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,2,2]) false 19200 :=
        B.rest v198 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 19200 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 19200 :=
        B.rest v198 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 19200 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,6,3,7]) false 19200 :=
        B.rest v66 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,6,3,7]) false 19200 :=
        B.rest v66 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 3) * ((X 1)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 1)) * ((X 3)) * ((X 1))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [8,10,9,11]) false 19200 :=
        B.rest v220 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [8,10,9,11]) false 19200 :=
        B.rest v220 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 4) * ((X 5) * ((X 4)⁻¹ * ((X 5)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 4)) * ((X 5)) * ((X 4))⁻¹ * ((X 5))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 19200 :=
        B.rest v264 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          0)⁻¹ * (1))))))))) 1 at v
      change R 19200 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
          * ((X 0)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,0,7,0,6,1,7,1]) false 19200 :=
        B.rest v264 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          0)⁻¹ * (1))))))))) 1 at v
      change R 19200 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 0))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 0))⁻¹) = ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹
          * ((X 0)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 19200 :=
        B.rest v328 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 19200 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
          (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
          0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [0,6,1,6,0,7,1,7]) false 19200 :=
        B.rest v328 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 0)⁻¹ * ((X
          3)⁻¹ * (1))))))))) 1 at v
      change R 19200 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ *
          (X 3)⁻¹)⁻¹ * ((X 3))⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 3)) * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹)⁻¹ * ((X 3))⁻¹) = ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X
          0)⁻¹ * ((X 3)⁻¹ * (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,14,5]) false 19200 :=
        B.rest v347 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [15,4,14,5]) false 19200 :=
        B.rest v347 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 19200 :=
        B.rest v388 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 19200 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 19200 :=
        B.rest v388 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X
          19)⁻¹ * (1))))))))) 1 at v
      change R 19200 (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X
          19))⁻¹) 1
      have hw : (((X 1) * (X 7) * (X 1)⁻¹) * ((X 7)) * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹ * ((X 19))⁻¹)
          = ((X 1) * ((X 7) * ((X 1)⁻¹ * ((X 7) * ((X 1) * ((X 7)⁻¹ * ((X 1)⁻¹ * ((X 19)⁻¹ *
          (1))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,13,15]) false 19200 :=
        B.rest v389 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,13,15]) false 19200 :=
        B.rest v389 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 6) * ((X 7) * ((X 6)⁻¹ * ((X 7)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 6)) * ((X 7)) * ((X 6))⁻¹ * ((X 7))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,0,5,1]) false 19200 :=
        B.rest v35 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,0,5,1]) false 19200 :=
        B.rest v35 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,6,5,7]) false 19200 :=
        B.rest v116 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,6,5,7]) false 19200 :=
        B.rest v116 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 2) * ((X 3) * ((X 2)⁻¹ * ((X 3)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 2)) * ((X 3)) * ((X 2))⁻¹ * ((X 3))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,8,5,9]) false 19200 :=
        B.rest v390 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [4,8,5,9]) false 19200 :=
        B.rest v390 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 19200 :=
        B.rest v391 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 19200 :=
        B.rest v391 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 19200 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,3,4,20,19,0,6,1,7,18,21,5,2,19,23]) false 19200 :=
        B.rest v410 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹
          * ((X 3)⁻¹ * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ *
          (1)))))))))))))))) 1 at v
      change R 19200 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹
          * (X 3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X
          3)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 11))⁻¹) = ((X 9) * ((X
          1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,0,6,1,7,21,5,2,23]) false 19200 :=
        B.rest v412 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X
          10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) 1 at v
      change R 19200 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X
          10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹) * ((X 10)⁻¹
          * (X 2)⁻¹ * (X 1)) * ((X 11))⁻¹) = ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) * ((X 3) * ((X
          0)⁻¹ * ((X 3)⁻¹ * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 11)⁻¹ * (1)))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
      have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) 1
      have hw : (((X 5)) * ((X 3)) * ((X 5) * (X 3))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 19200 :=
        B.rest v438 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
          (1)))))))) 1 at v
      change R 19200 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
          ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [6,10,7,11,4,25,5]) false 19200 :=
        B.rest v438 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 3) * ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ *
          (1)))))))) 1 at v
      change R 19200 (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 5)) * ((X 5) * (X 3))⁻¹ * ((X 2) * (X 12) * (X 2)⁻¹)⁻¹) = ((X 3) *
          ((X 5) * ((X 3)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X 2)⁻¹ * (1)))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹) 1
      have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹) 1
      have hw : (((X 2) * (X 12) * (X 2)⁻¹) * ((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 19200 :=
        B.rest v461 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X
          5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
      change R 19200 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
          ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
          2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [22,4,24,5,23,4,25,11,5]) false 19200 :=
        B.rest v461 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X 2) * ((X 12)⁻¹ * ((X
          5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) 1 at v
      change R 19200 (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X
          11))⁻¹ * ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 11)) * ((X 2) * (X 12) * (X 2)⁻¹) * ((X 2) * (X 12) * (X 2)⁻¹ * (X 11))⁻¹ *
          ((X 2) * (X 5) * (X 2)⁻¹)⁻¹) = ((X 11) * ((X 2) * ((X 12) * ((X 2)⁻¹ * ((X 11)⁻¹ * ((X
          2) * ((X 12)⁻¹ * ((X 5)⁻¹ * ((X 2)⁻¹ * (1)))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 9)) * ((X 2))⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) 1
      have hw : (((X 2)) * ((X 9)⁻¹) * ((X 2))⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) *
          (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
      have hw : (((X 5)) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9) * (X
          2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X
          9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹) 1
      have hw : (((X 5)) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X 5))⁻¹ * ((X 5) * (X 2) * (X 9)⁻¹ *
          (X 2)⁻¹ * (X 5)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [10,4,18,5,11,4,19,5,10,4,18,5,11,4,19,5]) true 19200 :=
        B.rest v473 rfl (by decide)
      have v := (odd _ _).mp b
      change R 19200 ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X
          2)⁻¹ * ((X 5) * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ *
          (1))))))))))))))))) j at v
      change R 19200 (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) *
          ((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) j
      have hw : (((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹) * ((X
          5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9) * (X 2)⁻¹)⁻¹) = ((X 5) *
          ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5) * ((X 2)
          * ((X 9) * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * (1))))))))))))))))) :=
          by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [10,4,19,5,11,4,18,5,10,4,19,5,11,4,18,5]) true 19200 :=
        B.rest v475 rfl (by decide)
      have v := (odd _ _).mp b
      change R 19200 ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X
          2)⁻¹ * ((X 5) * ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ *
          (1))))))))))))))))) j at v
      change R 19200 (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) *
          ((X 5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) j
      have hw : (((X 5) * (X 2) * (X 9)⁻¹ * (X 2)⁻¹ * (X 5)⁻¹) * ((X 2) * (X 9) * (X 2)⁻¹) * ((X
          5) * (X 2) * (X 9) * (X 2)⁻¹ * (X 5)⁻¹)⁻¹ * ((X 2) * (X 9)⁻¹ * (X 2)⁻¹)⁻¹) = ((X 5) *
          ((X 2) * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * ((X 5) * ((X 2)
          * ((X 9)⁻¹ * ((X 2)⁻¹ * ((X 5)⁻¹ * ((X 2) * ((X 9) * ((X 2)⁻¹ * (1))))))))))))))))) :=
          by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 19200 :=
        B.rest v476 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 19200 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 19200 :=
        B.rest v476 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 19200 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,39]) false 19200 :=
        B.rest v478 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 19200 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,39]) false 19200 :=
        B.rest v478 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 19200 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
          2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X
          2)⁻¹ * (X 1))⁻¹ * ((X 9))⁻¹) 1
      have hw : (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ *
          (X 1) * (X 9)⁻¹) * ((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X
          1))⁻¹ * ((X 9))⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 19200 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 (1) 1 at v
      change R 19200 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) *
          ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1)
          * (X 9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) 1
      have hw : (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9)⁻¹) * ((X 9)
          * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X
          9)⁻¹)⁻¹ * ((X 9)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [18,3,4,20,3,4,20,0,21,5,2,21,5,2,19,7]) false 19200 :=
        B.rest v484 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0)
          * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 19200 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          3))⁻¹) 1
      have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          0)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          3))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 0) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 3)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,3,4,20,19,0,18,21,5,2,21,5,2,7]) false 19200 :=
        B.rest v489 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
          0) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹
          * (1))))))))))))))))) 1 at v
      change R 19200 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
    · have b : B.Cell (digits [18,3,4,20,3,4,20,6,21,5,2,21,5,2,19,9]) false 19200 :=
        B.rest v494 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3)
          * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))))))) 1 at v
      change R 19200 (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ *
          ((X 3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          4))⁻¹) 1
      have hw : (((X 9)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1))⁻¹ * ((X
          3)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ * ((X
          4))⁻¹) = ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 3) *
          ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ * ((X 4)⁻¹ *
          (1))))))))))))))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [3,4,20,3,4,20,19,6,18,21,5,2,21,5,2,9]) false 19200 :=
        B.rest v498 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 9)⁻¹ * ((X
          3) * ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 4)⁻¹
          * (1))))))))))))))))) 1 at v
      change R 19200 (((X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹)⁻¹ * ((X 9) * (X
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
    · have b : B.Cell (digits [18,21,5,2,21,5,2,0,6,1,7,3,4,20,3,4,20,19,23]) false 19200 :=
        B.rest v522 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 9) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X
          0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹ * ((X 2) *
          ((X 10) * ((X 9)⁻¹ * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
      change R 19200 (((X 9) * (X 10)⁻¹ * (X 2)⁻¹ * (X 1) * (X 9)⁻¹) * ((X 9) * (X 10)⁻¹ * (X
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
    · have b : B.Cell (digits [21,5,2,21,5,2,19,0,6,1,7,18,3,4,20,3,4,20,23]) false 19200 :=
        B.rest v549 rfl (by decide)
      have v := (good _ _).mp b
      change R 19200 ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 1) * ((X 9)⁻¹ *
          ((X 0) * ((X 3) * ((X 0)⁻¹ * ((X 3)⁻¹ * ((X 9) * ((X 1)⁻¹ * ((X 2) * ((X 10) * ((X 1)⁻¹
          * ((X 2) * ((X 10) * ((X 11)⁻¹ * (1)))))))))))))))))))) 1 at v
      change R 19200 (((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 10)⁻¹ * (X 2)⁻¹ * (X 1)) * ((X 9))⁻¹ *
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
        B.rest v88 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,4,3,13]) false 1344 :=
        B.rest v88 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 6))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 1344 :=
        B.rest v198 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 1344 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [2,2,2]) false 1344 :=
        B.rest v198 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 1) * ((X 1) * ((X 1) * (1)))) 1 at v
      change R 1344 (((X 1)) * ((X 1)) * ((X 1))) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) 1
      have hw : (((X 3)) * ((X 0)) * ((X 3))⁻¹ * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 6)) * ((X 2)) * ((X 6))⁻¹ * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,14,5]) false 1344 :=
        B.rest v347 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [15,4,14,5]) false 1344 :=
        B.rest v347 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 7)⁻¹ * ((X 2) * ((X 7) * ((X 2)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 7))⁻¹ * ((X 2)) * ((X 7)) * ((X 2))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) 1
      have hw : (((X 1)) * ((X 7)) * ((X 1))⁻¹ * ((X 1) * (X 7) * (X 1)⁻¹)⁻¹) = (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [2,14,3,14,2,15,3,39]) false 1344 :=
        B.rest v388 rfl (by decide)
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
        B.rest v388 rfl (by decide)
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
        B.rest v391 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,8,13,9]) false 1344 :=
        B.rest v391 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 6) * ((X 4) * ((X 6)⁻¹ * ((X 4)⁻¹ * (1))))) 1 at v
      change R 1344 (((X 6)) * ((X 4)) * ((X 6))⁻¹ * ((X 4))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits []) false 1344 :=
        B.rest v129 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 (1) 1 at v
      change R 1344 (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X
          3)⁻¹)⁻¹) 1
      have hw : (((X 0) * (X 3) * (X 0)⁻¹ * (X 3)⁻¹)⁻¹ * ((X 0)) * ((X 3) * (X 0) * (X 3)⁻¹)⁻¹) =
          (1) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 1344 :=
        B.rest v476 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 1344 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [15,4,12,5,13]) false 1344 :=
        B.rest v476 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 7)⁻¹ * ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) 1 at v
      change R 1344 (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) 1
      have hw : (((X 7))⁻¹ * ((X 2)) * ((X 6) * (X 2) * (X 6)⁻¹)⁻¹) = ((X 7)⁻¹ * ((X 2) * ((X 6)
          * ((X 2)⁻¹ * ((X 6)⁻¹ * (1)))))) := by
        simp [mul_assoc]
      simpa only [hw] using v
    · have b : B.Cell (digits [12,14,39]) false 1344 :=
        B.rest v478 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 1344 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v
    · have b : B.Cell (digits [12,14,39]) false 1344 :=
        B.rest v478 rfl (by decide)
      have v := (good _ _).mp b
      change R 1344 ((X 6) * ((X 7) * ((X 19)⁻¹ * (1)))) 1 at v
      change R 1344 (((X 6)) * ((X 7)) * ((X 19))⁻¹) 1
      simpa only [mul_assoc,mul_one] using v

theorem transfer_vector {d k : ℕ} {η : ℝ} {Z : Rect d k}
    {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Step η Z Z (X i) (Y i)) (he : 0 ≤ η)
    (h : Rows (Bound Z η 16) X (-1)) :
    Arch.Seed (Bound Z η 19200) (restore X) (-1) ∧
    Chord.Pair (Bound Z η 1344) (restore X) (-1) :=
  recover X (metricBook m he) (-1) (Bound Z η) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) h

#print axioms transfer_vector
end
end MIPStar.Connes.Phase3Gap.ThinFlags
