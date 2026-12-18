module

public import Connes.Braid.Program

@[expose] public section
/-! The former solution.
Generated from the chosen signed cycles by generate.py. -/
namespace MIPStar.Connes.Braid

open Square Crest
open Fuse (Ledger Sign digits exactBook metricBook)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem transfer_exact {G : Type} [Group G] (j : G) (hj : Fuse.Sign j)
    (X : Fin 24 → G) (h : Crest.Scheme Eq X j) (hinv : X 10 * X 10 = 1) :
    FormerRows Eq (compact X) j := by
  let B := exactBook X j hj
  have v0 : B.Cell (digits [4,0,5,1]) false 48 := by
    change ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c20
  have v1 : B.Cell (digits [3,4,0,5,1,2]) false 50 := B.act (digits [3]) v0 rfl
  have v2 : B.Cell (digits [36,36,34,3]) false 48 := by
    change ((X 18) * ((X 18) * ((X 17) * ((X 1)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c8
  have v3 : B.Cell (digits [2,35,37,37]) false 48 := B.inv v2 rfl
  have v4 : B.Cell (digits [0,0,0,37]) false 48 := by
    change ((X 0) * ((X 0) * ((X 0) * ((X 18)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c7
  have v5 : B.Cell (digits [36,1,1,1]) false 48 := B.inv v4 rfl
  have v6 : B.Cell (digits [34,34,34,1]) false 48 := by
    change ((X 17) * ((X 17) * ((X 17) * ((X 0)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c6
  have v7 : B.Cell (digits [0,35,35,35]) false 48 := B.inv v6 rfl
  have v8 : B.Cell (digits [34,34,34,0,35,35,35,35,35,35]) false 54 := B.act (digits
        [34,34,34]) v7 rfl
  have v9 : B.Cell (digits [0,0,35,35,35,35,35,35]) false 102 := B.mul v7 v8 rfl
  have v10 : B.Cell (digits [34,34,34,34,34,34,0,35,35,35,35,35,35,35,35,35]) false 60 := B.act
        (digits [34,34,34,34,34,34]) v7 rfl
  have v11 : B.Cell (digits [0,0,0,35,35,35,35,35,35,35,35,35]) false 162 := B.mul v9 v10 rfl
  have v12 : B.Cell (digits [36,35,35,35,35,35,35,35,35,35]) false 210 := B.mul v5 v11 rfl
  have v13 : B.Cell (digits [34,34,34,34,34,34,34,34,34,36,35,35,35,35,35,35,35,35,35,35,35,35,
         35,35,35,35,35,35]) false 228 := B.act (digits [34,34,34,34,34,34,34,34,34]) v12 rfl
  have v14 : B.Cell (digits [36,36,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35])
        false 438 := B.mul v12 v13 rfl
  have v15 : B.Cell (digits [2,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]) false
        486 := B.mul v3 v14 rfl
  have v16 : B.Cell (digits [34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,0,35,35,
         35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,
         35]) false 86 := B.act (digits
        [34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34]) v7 rfl
  have v17 : B.Cell (digits [2,0,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,
         35]) false 572 := B.mul v15 v16 rfl
  have v18 : B.Cell (digits [34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,3]) false
        486 := B.inv v15 rfl
  have v19 : B.Cell (digits [3,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34]) false
        488 := B.act (digits [3]) v18 rfl
  have v20 : B.Cell (digits [34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,
         3,35,35,35]) false 532 := B.act (digits
        [34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34]) v19 rfl
  have v21 : B.Cell (digits [2,0,3,35,35,35]) false 1104 := B.mul v17 v20 rfl
  have v22 : B.Cell (digits [2,0,3,1]) false 1152 := B.mul v21 v6 rfl
  have v23 : B.Cell (digits [0,3,1,2]) false 1154 := B.act (digits [3]) v22 rfl
  have v24 : B.Cell (digits [3,0,2,1]) false 1154 := B.inv v23 rfl
  have v25 : B.Cell (digits [3,4,0,5,2,1]) false 1204 := B.mul v1 v24 rfl
  have v26 : B.Cell (digits [6,3,4,0,5,2,1,7]) false 1206 := B.act (digits [6]) v25 rfl
  have v27 : B.Cell (digits [6,0,7,9]) false 48 := by
    change ((X 3) * ((X 0) * ((X 3)⁻¹ * ((X 4)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c0
  have v28 : B.Cell (digits [6,3,4,0,5,2,7,9]) false 1254 := B.mul v26 v27 rfl
  have v29 : B.Cell (digits [0,5,2,7,9,6,3,4]) false 1260 := B.act (digits [5,2,7]) v28 rfl
  have v30 : B.Cell (digits [5,2,7,8,6,3,4,1]) false 1260 := B.inv v29 rfl
  have v31 : B.Cell (digits [4,8,5,9]) false 48 := by
    change ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c21
  have v32 : B.Cell (digits [3,4,8,5,9,2]) false 50 := B.act (digits [3]) v31 rfl
  have v33 : B.Cell (digits [2,8,3,9]) false 48 := by
    change ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 4)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c10
  have v34 : B.Cell (digits [8,3,9,2]) false 50 := B.act (digits [3]) v33 rfl
  have v35 : B.Cell (digits [3,8,2,9]) false 50 := B.inv v34 rfl
  have v36 : B.Cell (digits [3,4,8,5,2,9]) false 100 := B.mul v32 v35 rfl
  have v37 : B.Cell (digits [6,3,4,8,5,2,9,7]) false 102 := B.act (digits [6]) v36 rfl
  have v38 : B.Cell (digits [6,8,7,11]) false 48 := by
    change ((X 3) * ((X 4) * ((X 3)⁻¹ * ((X 5)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c1
  have v39 : B.Cell (digits [6,3,4,8,5,2,7,11]) false 150 := B.mul v37 v38 rfl
  have v40 : B.Cell (digits [8,5,2,7,11,6,3,4]) false 156 := B.act (digits [5,2,7]) v39 rfl
  have v41 : B.Cell (digits [5,2,7,10,6,3,4,9]) false 156 := B.inv v40 rfl
  have v42 : B.Cell (digits [2,10,3,13]) false 48 := by
    change ((X 1) * ((X 5) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c4
  have v43 : B.Cell (digits [10,3,13,2]) false 50 := B.act (digits [3]) v42 rfl
  have v44 : B.Cell (digits [3,12,2,11]) false 50 := B.inv v43 rfl
  have v45 : B.Cell (digits [6,3,12,2,11,7]) false 52 := B.act (digits [6]) v44 rfl
  have v46 : B.Cell (digits [6,6,0,7,9,7]) false 50 := B.act (digits [6]) v27 rfl
  have v47 : B.Cell (digits [6,6,0,7,7,11]) false 98 := B.mul v46 v38 rfl
  have v48 : B.Cell (digits [10,6,6,1,7,7]) false 98 := B.inv v47 rfl
  have v49 : B.Cell (digits [6,10,6,6,1,7,7,7]) false 100 := B.act (digits [6]) v48 rfl
  have v50 : B.Cell (digits [6,6,6,21]) false 48 := by
    change ((X 3) * ((X 3) * ((X 3) * ((X 10)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c2
  have v51 : B.Cell (digits [20,7,7,7]) false 48 := B.inv v50 rfl
  have v52 : B.Cell (digits [7,7,7,20]) false 54 := B.act (digits [7,7,7]) v51 rfl
  have v53 : B.Cell (digits [20,0,7,7,7,20,1,21]) false 58 := B.act (digits [20,0]) v52 rfl
  have v54 : B.Cell (digits [6,6,6,0,7,7,7,20,1,21]) false 106 := B.mul v50 v53 rfl
  have v55 : B.Cell (digits [20,0,35,35,35,21]) false 50 := B.act (digits [20]) v7 rfl
  have v56 : B.Cell (digits [1,34,34,34]) false 50 := B.act (digits [1]) v6 rfl
  have v57 : B.Cell (digits [20,34,34,34,21,1,34,34,34,20,35,35,35,21]) false 60 := B.act
        (digits [20,34,34,34,21]) v56 rfl
  have v58 : B.Cell (digits [20,0,21,1,34,34,34,20,35,35,35,21]) false 110 := B.mul v55 v57 rfl
  have v59 : B.Cell (digits [20,34,21,35]) false 48 := by
    change ((X 10) * ((X 17) * ((X 10)⁻¹ * ((X 17)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c3
  have v60 : B.Cell (digits [34,20,34,21,35,35]) false 50 := B.act (digits [34]) v59 rfl
  have v61 : B.Cell (digits [20,34,34,21,35,35]) false 98 := B.mul v59 v60 rfl
  have v62 : B.Cell (digits [34,34,20,34,21,35,35,35]) false 52 := B.act (digits [34,34]) v59 rfl
  have v63 : B.Cell (digits [20,34,34,34,21,35,35,35]) false 150 := B.mul v61 v62 rfl
  have v64 : B.Cell (digits [20,0,21,1]) false 260 := B.mul v58 v63 rfl
  have v65 : B.Cell (digits [6,6,6,0,7,7,7,1]) false 366 := B.mul v54 v64 rfl
  have v66 : B.Cell (digits [6,10,7,1]) false 466 := B.mul v49 v65 rfl
  have v67 : B.Cell (digits [6,3,12,2,7,1]) false 518 := B.mul v45 v66 rfl
  have v68 : B.Cell (digits [5,12,2,7,1,6,3,4]) false 524 := B.act (digits [5,2,7]) v67 rfl
  have v69 : B.Cell (digits [5,2,7,0,6,3,13,4]) false 524 := B.inv v68 rfl
  have v70 : B.Cell (digits [10,12,11,13]) false 48 := by
    change ((X 5) * ((X 6) * ((X 5)⁻¹ * ((X 6)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c11
  have v71 : B.Cell (digits []) false 0 := B.refl rfl
  have v72 : B.Cell (digits [34,34,34,34,34,34,34,34,34,1,1,1]) false 162 := B.inv v11 rfl
  have v73 : B.Cell (digits [1,1,1,34,34,34,34,34,34,34,34,34]) false 168 := B.act (digits
        [1,1,1]) v72 rfl
  have v74 : B.Cell (digits [34,34,34,34,34,34,34,34,34,34,1,1,1,35]) false 188 := B.act
        (digits [34,34,34,34,34,34,34,34,34,34]) v73 rfl
  have v75 : B.Cell (digits [0,0,0,34,1,1,1,35]) false 350 := B.mul v11 v74 rfl
  have v76 : B.Cell (digits [34,0,0,0,35,1,1,1]) false 350 := B.inv v75 rfl
  have v77 : B.Cell (digits [0,0,0,34,0,0,0,35,1,1,1,1,1,1]) false 356 := B.act (digits
        [0,0,0]) v76 rfl
  have v78 : B.Cell (digits [34,34,34,34,34,34,34,34,34,0,0,0,35,35,35,35,35,35,35,35,35,35,35,
         35,35,35,35,35,35,35]) false 180 := B.act (digits [34,34,34,34,34,34,34,34,34]) v11 rfl
  have v79 : B.Cell (digits
        [0,0,0,0,0,0,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]) false 342 := B.mul
        v11 v78 rfl
  have v80 : B.Cell (digits [0,0,0,0,0,0,34,3]) false 828 := B.mul v79 v18 rfl
  have v81 : B.Cell (digits [0,0,0,34,0,0,0,3]) false 1184 := B.mul v77 v80 rfl
  have v82 : B.Cell (digits [2,2,2]) false 48 := by
    change ((X 1) * ((X 1) * ((X 1) * (1)))) = 1
    simpa only [mul_assoc, mul_one] using h.c9
  have v83 : B.Cell (digits [6,6,6,0,7,9,7,7]) false 52 := B.act (digits [6,6]) v27 rfl
  have v84 : B.Cell (digits [6,6,8,7,11,7]) false 50 := B.act (digits [6]) v38 rfl
  have v85 : B.Cell (digits [6,6,6,0,7,7,11,7]) false 102 := B.mul v83 v84 rfl
  have v86 : B.Cell (digits [6,10,6,6,1,7,7,7]) false 102 := B.inv v85 rfl
  have v87 : B.Cell (digits [6,10,7,20,1,21]) false 208 := B.mul v86 v54 rfl
  have v88 : B.Cell (digits [6,10,7,1]) false 468 := B.mul v87 v64 rfl
  have v89 : B.Cell (digits [10,6,10,7,1,11]) false 470 := B.act (digits [10]) v88 rfl
  have v90 : B.Cell (digits [6,8,10,7,1,11]) false 518 := B.mul v38 v89 rfl
  have v91 : B.Cell (digits [10,6,9,7]) false 48 := B.inv v38 rfl
  have v92 : B.Cell (digits [6,9,7,10]) false 54 := B.act (digits [6,9,7]) v91 rfl
  have v93 : B.Cell (digits [10,0,6,9,7,10,1,11]) false 58 := B.act (digits [10,0]) v92 rfl
  have v94 : B.Cell (digits [6,8,10,9,7,10,1,11]) false 576 := B.mul v90 v93 rfl
  have v95 : B.Cell (digits [0,6,11,7]) false 468 := B.inv v88 rfl
  have v96 : B.Cell (digits [6,11,7,0]) false 474 := B.act (digits [6,11,7]) v95 rfl
  have v97 : B.Cell (digits [10,0,11,6,11,7,0,10,1,11]) false 480 := B.act (digits [10,0,11])
        v96 rfl
  have v98 : B.Cell (digits [6,8,10,9,11,7,0,10,1,11]) false 1056 := B.mul v94 v97 rfl
  have v99 : B.Cell (digits [10,0,11,1,6,10,8,11,9,7]) false 1056 := B.inv v98 rfl
  have v100 : B.Cell (digits [8,6,8,7,11,9]) false 50 := B.act (digits [8]) v38 rfl
  have v101 : B.Cell (digits [6,0,8,7,11,9]) false 98 := B.mul v27 v100 rfl
  have v102 : B.Cell (digits [8,6,1,7]) false 48 := B.inv v27 rfl
  have v103 : B.Cell (digits [6,1,7,8]) false 54 := B.act (digits [6,1,7]) v102 rfl
  have v104 : B.Cell (digits [8,10,6,1,7,8,11,9]) false 58 := B.act (digits [8,10]) v103 rfl
  have v105 : B.Cell (digits [6,0,8,1,7,8,11,9]) false 156 := B.mul v101 v104 rfl
  have v106 : B.Cell (digits [8,10,9,6,9,7,10,8,11,9]) false 60 := B.act (digits [8,10,9]) v92 rfl
  have v107 : B.Cell (digits [6,0,8,1,9,7,10,8,11,9]) false 216 := B.mul v105 v106 rfl
  have v108 : B.Cell (digits [8,10,9,11,6,8,0,9,1,7]) false 216 := B.inv v107 rfl
  have v109 : B.Cell (digits [8,0,9,39]) false 48 := by
    change ((X 4) * ((X 0) * ((X 4)⁻¹ * ((X 19)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c12
  have v110 : B.Cell (digits [23,0,39]) false 48 := by
    change ((X 11)⁻¹ * ((X 0) * ((X 19)⁻¹ * (1)))) = 1
    simpa only [mul_assoc, mul_one] using h.c33
  have v111 : B.Cell (digits [38,1,22]) false 48 := B.inv v110 rfl
  have v112 : B.Cell (digits [8,0,9,1,22]) false 96 := B.mul v109 v111 rfl
  have v113 : B.Cell (digits [23,0,8,1,9]) false 96 := B.inv v112 rfl
  have v114 : B.Cell (digits [0,8,1,9,23]) false 104 := B.act (digits [0,8,1,9]) v113 rfl
  have v115 : B.Cell (digits [6,0,8,1,9,23,7]) false 106 := B.act (digits [6]) v114 rfl
  have v116 : B.Cell (digits [8,10,9,11,6,23,7]) false 322 := B.mul v108 v115 rfl
  have v117 : B.Cell (digits [6,8,10,9,11,6,23,7,7]) false 324 := B.act (digits [6]) v116 rfl
  have v118 : B.Cell (digits [10,0,11,1,6,6,23,7,7]) false 1380 := B.mul v99 v117 rfl
  have v119 : B.Cell (digits [6,6,22,7,7,0,10,1,11]) false 1380 := B.inv v118 rfl
  have v120 : B.Cell (digits [10,7,1,6]) false 470 := B.act (digits [7]) v88 rfl
  have v121 : B.Cell (digits [7,0,6,11]) false 470 := B.inv v120 rfl
  have v122 : B.Cell (digits [0,7,9,6]) false 50 := B.act (digits [7]) v27 rfl
  have v123 : B.Cell (digits [7,8,6,1]) false 50 := B.inv v122 rfl
  have v124 : B.Cell (digits [10,7,8,6,1,11]) false 52 := B.act (digits [10]) v123 rfl
  have v125 : B.Cell (digits [7,0,8,6,1,11]) false 522 := B.mul v121 v124 rfl
  have v126 : B.Cell (digits [7,1,6,10]) false 476 := B.act (digits [7,1,6]) v120 rfl
  have v127 : B.Cell (digits [10,0,7,1,6,10,1,11]) false 480 := B.act (digits [10,0]) v126 rfl
  have v128 : B.Cell (digits [7,0,8,1,6,10,1,11]) false 1002 := B.mul v125 v127 rfl
  have v129 : B.Cell (digits [7,9,6,0]) false 56 := B.act (digits [7,9,6]) v122 rfl
  have v130 : B.Cell (digits [10,0,11,7,9,6,0,10,1,11]) false 62 := B.act (digits [10,0,11])
        v129 rfl
  have v131 : B.Cell (digits [7,0,8,1,9,6,0,10,1,11]) false 1064 := B.mul v128 v130 rfl
  have v132 : B.Cell (digits [10,0,11,1,7,8,0,9,1,6]) false 1064 := B.inv v131 rfl
  have v133 : B.Cell (digits [7,0,8,1,9,23,6]) false 106 := B.act (digits [7]) v114 rfl
  have v134 : B.Cell (digits [10,0,11,1,7,23,6]) false 1170 := B.mul v132 v133 rfl
  have v135 : B.Cell (digits [7,22,6,25]) false 48 := by
    change ((X 3)⁻¹ * ((X 11) * ((X 3) * ((X 12)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c25
  have v136 : B.Cell (digits [10,0,11,1,25]) false 1218 := B.mul v134 v135 rfl
  have v137 : B.Cell (digits [6,6,22,7,7,25]) false 2598 := B.mul v119 v136 rfl
  have v138 : B.Cell (digits [24,6,8,7,11,25]) false 50 := B.act (digits [24]) v38 rfl
  have v139 : B.Cell (digits [6,6,22,7,8,7,11,25]) false 2648 := B.mul v137 v138 rfl
  have v140 : B.Cell (digits [24,6,6,23,7,7]) false 2598 := B.inv v137 rfl
  have v141 : B.Cell (digits [6,6,23,7,7,24]) false 2608 := B.act (digits [6,6,23,7,7]) v140 rfl
  have v142 : B.Cell (digits [24,10,6,6,23,7,7,24,11,25]) false 2612 := B.act (digits [24,10])
        v141 rfl
  have v143 : B.Cell (digits [6,6,22,7,8,6,23,7,7,24,11,25]) false 5260 := B.mul v139 v142 rfl
  have v144 : B.Cell (digits [24,10,25,6,9,7,10,24,11,25]) false 60 := B.act (digits
        [24,10,25]) v92 rfl
  have v145 : B.Cell (digits [6,6,22,7,8,6,23,7,9,7,10,24,11,25]) false 5320 := B.mul v143 v144 rfl
  have v146 : B.Cell (digits [24,10,25,11,6,8,6,22,7,9,6,23,7,7]) false 5320 := B.inv v145 rfl
  have v147 : B.Cell (digits [6,22,0,7,9,6,23,7]) false 54 := B.act (digits [6,22,7]) v27 rfl
  have v148 : B.Cell (digits [6,22,7,8,6,23,1,7,8,6,22,7,9,6,23,7]) false 68 := B.act (digits
        [6,22,7,8,6,23,7]) v103 rfl
  have v149 : B.Cell (digits [6,22,0,23,1,7,8,6,22,7,9,6,23,7]) false 122 := B.mul v147 v148 rfl
  have v150 : B.Cell (digits [6,22,7,8,6,23,7,9,6,0,22,1,23,7]) false 122 := B.inv v149 rfl
  have v151 : B.Cell (digits [23,0,22,1]) false 48 := by
    change ((X 11)⁻¹ * ((X 0) * ((X 11) * ((X 0)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c13
  have v152 : B.Cell (digits [0,23,1,22]) false 48 := B.inv v151 rfl
  have v153 : B.Cell (digits [22,0,23,1]) false 50 := B.act (digits [22]) v152 rfl
  have v154 : B.Cell (digits [6,22,0,23,1,7]) false 52 := B.act (digits [6]) v153 rfl
  have v155 : B.Cell (digits [6,22,7,8,6,23,7,9]) false 174 := B.mul v150 v154 rfl
  have v156 : B.Cell (digits [6,6,22,7,8,6,23,7,9,7]) false 176 := B.act (digits [6]) v155 rfl
  have v157 : B.Cell (digits [24,10,25,11]) false 5496 := B.mul v146 v156 rfl
  have v158 : B.Cell (digits [10,24,11,25]) false 5496 := B.inv v157 rfl
  have v159 : B.Cell (digits [24,11,25,10]) false 5498 := B.act (digits [11]) v158 rfl
  have v160 : B.Cell (digits [24,6,10,7,1,25]) false 470 := B.act (digits [24]) v88 rfl
  have v161 : B.Cell (digits [6,6,22,7,10,7,1,25]) false 3068 := B.mul v137 v160 rfl
  have v162 : B.Cell (digits [24,0,6,6,23,7,7,24,1,25]) false 2612 := B.act (digits [24,0])
        v141 rfl
  have v163 : B.Cell (digits [6,6,22,7,10,6,23,7,7,24,1,25]) false 5680 := B.mul v161 v162 rfl
  have v164 : B.Cell (digits [24,0,25,6,11,7,0,24,1,25]) false 480 := B.act (digits [24,0,25])
        v96 rfl
  have v165 : B.Cell (digits [6,6,22,7,10,6,23,7,11,7,0,24,1,25]) false 6160 := B.mul v163 v164 rfl
  have v166 : B.Cell (digits [24,0,25,1,6,10,6,22,7,11,6,23,7,7]) false 6160 := B.inv v165 rfl
  have v167 : B.Cell (digits [6,22,8,7,11,6,23,7]) false 54 := B.act (digits [6,22,7]) v38 rfl
  have v168 : B.Cell (digits [6,22,7,10,6,23,9,7,10,6,22,7,11,6,23,7]) false 68 := B.act
        (digits [6,22,7,10,6,23,7]) v92 rfl
  have v169 : B.Cell (digits [6,22,8,23,9,7,10,6,22,7,11,6,23,7]) false 122 := B.mul v167 v168 rfl
  have v170 : B.Cell (digits [6,22,7,10,6,23,7,11,6,8,22,9,23,7]) false 122 := B.inv v169 rfl
  have v171 : B.Cell (digits [22,8,23,9]) false 48 := by
    change ((X 11) * ((X 4) * ((X 11)⁻¹ * ((X 4)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c14
  have v172 : B.Cell (digits [6,22,8,23,9,7]) false 50 := B.act (digits [6]) v171 rfl
  have v173 : B.Cell (digits [6,22,7,10,6,23,7,11]) false 172 := B.mul v170 v172 rfl
  have v174 : B.Cell (digits [6,6,22,7,10,6,23,7,11,7]) false 174 := B.act (digits [6]) v173 rfl
  have v175 : B.Cell (digits [24,0,25,1]) false 6334 := B.mul v166 v174 rfl
  have v176 : B.Cell (digits [20,8,6,1,7,21]) false 50 := B.act (digits [20]) v102 rfl
  have v177 : B.Cell (digits [21,6,6,6]) false 50 := B.act (digits [21]) v50 rfl
  have v178 : B.Cell (digits [6,6,6,6,21,7]) false 58 := B.act (digits [6,6,6,6]) v177 rfl
  have v179 : B.Cell (digits [20,6,21,7]) false 106 := B.mul v51 v178 rfl
  have v180 : B.Cell (digits [6,20,0,21,1,7]) false 262 := B.act (digits [6]) v64 rfl
  have v181 : B.Cell (digits [20,6,0,21,1,7]) false 368 := B.mul v179 v180 rfl
  have v182 : B.Cell (digits [6,20,7,21]) false 106 := B.inv v179 rfl
  have v183 : B.Cell (digits [20,7,21,6]) false 112 := B.act (digits [20,7,21]) v182 rfl
  have v184 : B.Cell (digits [6,0,20,7,21,6,1,7]) false 116 := B.act (digits [6,0]) v183 rfl
  have v185 : B.Cell (digits [20,6,0,7,21,6,1,7]) false 484 := B.mul v181 v184 rfl
  have v186 : B.Cell (digits [20,8,21,6,1,7]) false 534 := B.mul v176 v185 rfl
  have v187 : B.Cell (digits [20,8,21,9]) false 582 := B.mul v186 v27 rfl
  have v188 : B.Cell (digits [20,10,6,9,7,21]) false 50 := B.act (digits [20]) v91 rfl
  have v189 : B.Cell (digits [6,20,8,21,9,7]) false 584 := B.act (digits [6]) v187 rfl
  have v190 : B.Cell (digits [20,6,8,21,9,7]) false 690 := B.mul v179 v189 rfl
  have v191 : B.Cell (digits [6,8,20,7,21,6,9,7]) false 116 := B.act (digits [6,8]) v183 rfl
  have v192 : B.Cell (digits [20,6,8,7,21,6,9,7]) false 806 := B.mul v190 v191 rfl
  have v193 : B.Cell (digits [20,10,21,6,9,7]) false 856 := B.mul v188 v192 rfl
  have v194 : B.Cell (digits [20,10,21,11]) false 904 := B.mul v193 v38 rfl
  have v195 : B.Cell (digits [2,7,24,6,6,23,7,3]) false 2602 := B.act (digits [2,7]) v140 rfl
  have v196 : B.Cell (digits [8,2,10,3,13,9]) false 50 := B.act (digits [8]) v42 rfl
  have v197 : B.Cell (digits [2,8,10,3,13,9]) false 98 := B.mul v33 v196 rfl
  have v198 : B.Cell (digits [8,2,9,3]) false 48 := B.inv v33 rfl
  have v199 : B.Cell (digits [2,9,3,8]) false 54 := B.act (digits [2,9,3]) v198 rfl
  have v200 : B.Cell (digits [8,12,2,9,3,8,13,9]) false 58 := B.act (digits [8,12]) v199 rfl
  have v201 : B.Cell (digits [2,8,10,9,3,8,13,9]) false 156 := B.mul v197 v200 rfl
  have v202 : B.Cell (digits [12,2,11,3]) false 48 := B.inv v42 rfl
  have v203 : B.Cell (digits [2,11,3,12]) false 54 := B.act (digits [2,11,3]) v202 rfl
  have v204 : B.Cell (digits [8,12,9,2,11,3,12,8,13,9]) false 60 := B.act (digits [8,12,9])
        v203 rfl
  have v205 : B.Cell (digits [2,8,10,9,11,3,12,8,13,9]) false 216 := B.mul v201 v204 rfl
  have v206 : B.Cell (digits [8,12,9,13,2,10,8,11,9,3]) false 216 := B.inv v205 rfl
  have v207 : B.Cell (digits [2,8,10,9,11,6,23,7,3]) false 324 := B.act (digits [2]) v116 rfl
  have v208 : B.Cell (digits [8,12,9,13,2,6,23,7,3]) false 540 := B.mul v206 v207 rfl
  have v209 : B.Cell (digits [2,6,22,7,3,12,8,13,9]) false 540 := B.inv v208 rfl
  have v210 : B.Cell (digits [8,12,47,27]) false 48 := by
    change ((X 4) * ((X 6) * ((X 23)⁻¹ * ((X 13)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c27
  have v211 : B.Cell (digits [12,8,47]) false 48 := by
    change ((X 6) * ((X 4) * ((X 23)⁻¹ * (1)))) = 1
    simpa only [mul_assoc, mul_one] using h.c26
  have v212 : B.Cell (digits [46,9,13]) false 48 := B.inv v211 rfl
  have v213 : B.Cell (digits [26,46,9,13,27]) false 50 := B.act (digits [26]) v212 rfl
  have v214 : B.Cell (digits [8,12,9,13,27]) false 98 := B.mul v210 v213 rfl
  have v215 : B.Cell (digits [2,6,22,7,3,27]) false 638 := B.mul v209 v214 rfl
  have v216 : B.Cell (digits [2,7,24,6,3,27]) false 3240 := B.mul v195 v215 rfl
  have v217 : B.Cell (digits [5,2,7,24,6,3,27,4]) false 3242 := B.act (digits [5]) v216 rfl
  have v218 : B.Cell (digits [2,4,3,15]) false 48 := by
    change ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 7)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c5
  have v219 : B.Cell (digits [2,16,3,19]) false 48 := by
    change ((X 1) * ((X 8) * ((X 1)⁻¹ * ((X 9)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c17
  have v220 : B.Cell (digits [14,4,15,41]) false 48 := by
    change ((X 7) * ((X 2) * ((X 7)⁻¹ * ((X 20)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c15
  have v221 : B.Cell (digits [17,4,41]) false 48 := by
    change ((X 8)⁻¹ * ((X 2) * ((X 20)⁻¹ * (1)))) = 1
    simpa only [mul_assoc, mul_one] using h.c34
  have v222 : B.Cell (digits [40,5,16]) false 48 := B.inv v221 rfl
  have v223 : B.Cell (digits [14,4,15,5,16]) false 96 := B.mul v220 v222 rfl
  have v224 : B.Cell (digits [17,4,14,5,15]) false 96 := B.inv v223 rfl
  have v225 : B.Cell (digits [4,14,5,15,17]) false 104 := B.act (digits [4,14,5,15]) v224 rfl
  have v226 : B.Cell (digits [14,16,15,17]) false 48 := by
    change ((X 7) * ((X 8) * ((X 7)⁻¹ * ((X 8)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c19
  have v227 : B.Cell (digits [16,14,17,15]) false 48 := B.inv v226 rfl
  have v228 : B.Cell (digits [4,14,5,17,15]) false 152 := B.mul v225 v227 rfl
  have v229 : B.Cell (digits [14,16,43]) false 48 := by
    change ((X 7) * ((X 8) * ((X 21)⁻¹ * (1)))) = 1
    simpa only [mul_assoc, mul_one] using h.c35
  have v230 : B.Cell (digits [4,14,5,43]) false 200 := B.mul v228 v229 rfl
  have v231 : B.Cell (digits [18,16,19,43]) false 48 := by
    change ((X 9) * ((X 8) * ((X 9)⁻¹ * ((X 21)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c18
  have v232 : B.Cell (digits [17,4,16,5]) false 48 := by
    change ((X 8)⁻¹ * ((X 2) * ((X 8) * ((X 2)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c16
  have v233 : B.Cell (digits [4,16,5,17]) false 50 := B.act (digits [16]) v232 rfl
  have v234 : B.Cell (digits [4,10,5,11]) false 48 := by
    change ((X 2) * ((X 5) * ((X 2)⁻¹ * ((X 5)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c22
  have v235 : B.Cell (digits [14,10,15,11]) false 48 := by
    change ((X 7) * ((X 5) * ((X 7)⁻¹ * ((X 5)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c23
  have v236 : B.Cell (digits [24,0,10,1,11]) false 1218 := B.inv v136 rfl
  have v237 : B.Cell (digits [5,24,0,10,1,11,4]) false 1220 := B.act (digits [5]) v236 rfl
  have v238 : B.Cell (digits [10,5,11,4]) false 50 := B.act (digits [5]) v234 rfl
  have v239 : B.Cell (digits [5,10,4,11]) false 50 := B.inv v238 rfl
  have v240 : B.Cell (digits [0,5,1,4]) false 50 := B.act (digits [5]) v0 rfl
  have v241 : B.Cell (digits [5,0,4,1]) false 50 := B.inv v240 rfl
  have v242 : B.Cell (digits [10,5,0,4,1,11]) false 52 := B.act (digits [10]) v241 rfl
  have v243 : B.Cell (digits [5,10,0,4,1,11]) false 102 := B.mul v239 v242 rfl
  have v244 : B.Cell (digits [5,11,4,10]) false 56 := B.act (digits [5,11,4]) v238 rfl
  have v245 : B.Cell (digits [10,0,5,11,4,10,1,11]) false 60 := B.act (digits [10,0]) v244 rfl
  have v246 : B.Cell (digits [5,10,0,11,4,10,1,11]) false 162 := B.mul v243 v245 rfl
  have v247 : B.Cell (digits [5,1,4,0]) false 56 := B.act (digits [5,1,4]) v240 rfl
  have v248 : B.Cell (digits [10,0,11,5,1,4,0,10,1,11]) false 62 := B.act (digits [10,0,11])
        v247 rfl
  have v249 : B.Cell (digits [5,10,0,11,1,4,0,10,1,11]) false 224 := B.mul v246 v248 rfl
  have v250 : B.Cell (digits [5,24,4,0,10,1,11]) false 1444 := B.mul v237 v249 rfl
  have v251 : B.Cell (digits [5,24,4,25]) false 2662 := B.mul v250 v136 rfl
  have v252 : B.Cell (digits [24,5,25,4]) false 2662 := B.inv v251 rfl
  have v253 : B.Cell (digits [25,5,24,4]) false 2664 := B.act (digits [25]) v251 rfl
  have v254 : B.Cell (digits [5,24,26,4,25,5,24,27,25,4]) false 2672 := B.act (digits
        [5,24,26,4]) v253 rfl
  have v255 : B.Cell (digits [24,5,26,4,25,5,24,27,25,4]) false 5334 := B.mul v252 v254 rfl
  have v256 : B.Cell (digits [24,26,45,31]) false 48 := by
    change ((X 12) * ((X 13) * ((X 22)⁻¹ * ((X 15)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c29
  have v257 : B.Cell (digits [4,12,5,31]) false 48 := by
    change ((X 2) * ((X 6) * ((X 2)⁻¹ * ((X 15)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c24
  have v258 : B.Cell (digits [30,4,13,5]) false 48 := B.inv v257 rfl
  have v259 : B.Cell (digits [26,24,45]) false 48 := by
    change ((X 13) * ((X 12) * ((X 22)⁻¹ * (1)))) = 1
    simpa only [mul_assoc, mul_one] using h.c28
  have v260 : B.Cell (digits [44,25,27]) false 48 := B.inv v259 rfl
  have v261 : B.Cell (digits [4,12,5,44,25,27,4,13,5]) false 54 := B.act (digits [4,12,5]) v260 rfl
  have v262 : B.Cell (digits [30,44,25,27,4,13,5]) false 102 := B.mul v258 v261 rfl
  have v263 : B.Cell (digits [24,26,25,27,4,13,5]) false 150 := B.mul v256 v262 rfl
  have v264 : B.Cell (digits [5,24,26,25,27,4,13]) false 152 := B.act (digits [5]) v263 rfl
  have v265 : B.Cell (digits [24,5,26,4,25,5,27,4,13]) false 5486 := B.mul v255 v264 rfl
  have v266 : B.Cell (digits [25,5,27,4,13,24,5,26,4]) false 5494 := B.act (digits [5,27,4,25])
        v265 rfl
  have v267 : B.Cell (digits [4,20,5,29]) false 48 := by
    change ((X 2) * ((X 10) * ((X 2)⁻¹ * ((X 14)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c30
  have v268 : B.Cell (digits [12,4,20,5,29,13]) false 50 := B.act (digits [12]) v267 rfl
  have v269 : B.Cell (digits [12,28,13,4,20,5,29,12,29,13]) false 54 := B.act (digits
        [12,28,13]) v267 rfl
  have v270 : B.Cell (digits [12,4,20,5,13,4,20,5,29,12,29,13]) false 104 := B.mul v268 v269 rfl
  have v271 : B.Cell (digits [12,28,4,21,5,13]) false 50 := B.inv v268 rfl
  have v272 : B.Cell (digits [12,4,21,5,28,13]) false 60 := B.act (digits [12,4,21,5,13]) v271 rfl
  have v273 : B.Cell (digits [12,28,13,28,12,4,21,5,28,13,29,12,29,13]) false 68 := B.act
        (digits [12,28,13,28]) v272 rfl
  have v274 : B.Cell (digits [12,4,20,5,13,4,20,5,12,4,21,5,28,13,29,12,29,13]) false 172 :=
        B.mul v270 v273 rfl
  have v275 : B.Cell (digits [28,4,21,5]) false 48 := B.inv v267 rfl
  have v276 : B.Cell (digits [4,21,5,28]) false 54 := B.act (digits [4,21,5]) v275 rfl
  have v277 : B.Cell (digits [12,28,13,28,12,29,13,4,21,5,28,12,28,13,29,12,29,13]) false 68 :=
        B.act (digits [12,28,13,28,12,29,13]) v276 rfl
  have v278 : B.Cell (digits [12,4,20,5,13,4,20,5,12,4,21,5,13,4,21,5,28,12,28,13,29,12,29,13])
        false 240 := B.mul v274 v277 rfl
  have v279 : B.Cell (digits [12,28,13,33]) false 48 := by
    change ((X 6) * ((X 14) * ((X 6)⁻¹ * ((X 16)⁻¹ * (1))))) = 1
    simpa only [mul_assoc, mul_one] using h.c31
  have v280 : B.Cell (digits [32,12,29,13]) false 48 := B.inv v279 rfl
  have v281 : B.Cell (digits [12,29,13,32]) false 54 := B.act (digits [12,29,13]) v280 rfl
  have v282 : B.Cell (digits [32,28,12,29,13,32,29,33]) false 58 := B.act (digits [32,28]) v281 rfl
  have v283 : B.Cell (digits [12,28,13,28,12,29,13,32,29,33]) false 106 := B.mul v279 v282 rfl
  have v284 : B.Cell (digits [32,28,33,29]) true 48 := by
    change ((X 16) * ((X 14) * ((X 16)⁻¹ * ((X 14)⁻¹ * (1))))) = j
    simpa only [mul_assoc, mul_one] using h.c32
  have v285 : B.Cell (digits [12,28,13,28,12,29,13,29]) true 154 := B.mul v283 v284 rfl
  have v286 : B.Cell (digits [12,4,20,5,13,4,20,5,12,4,21,5,13,4,21,5]) true 394 := B.mul v278
        v285 rfl
  have v287 : B.Cell (digits [5,12,4,20,5,13,4,20,5,12,4,21,5,13,4,21]) true 396 := B.act
        (digits [5]) v286 rfl
  have v288 : B.Cell (digits [0,10,1,11,24]) false 1226 := B.act (digits [0,10,1,11]) v236 rfl
  have v289 : B.Cell (digits [11,0,10,1,11,24,10]) false 1228 := B.act (digits [11]) v288 rfl
  have v290 : B.Cell (digits [11,25,10,24]) false 5500 := B.act (digits [11,25]) v158 rfl
  have v291 : B.Cell (digits [11,0,10,1,24]) false 6728 := B.mul v289 v290 rfl
  have v292 : B.Cell (digits [25,0,11,1,10]) false 6728 := B.inv v291 rfl
  have v293 : B.Cell (digits [0,11,1,10,25]) false 6736 := B.act (digits [0,11,1,10]) v292 rfl
  have v294 : B.Cell (digits [24,11,0,10,1]) false 6736 := B.inv v293 rfl
  have v295 : B.Cell (digits [42,17,15]) false 48 := B.inv v229 rfl
  have v296 : B.Cell (digits [42,15,17]) false 96 := B.mul v295 v226 rfl
  have v297 : B.Cell (digits [16,14,43]) false 96 := B.inv v296 rfl
  constructor
  · have v := v30
    change ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹ * ((X 4) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 0)⁻¹ *
        (1))))))))) = 1 at v
    change (((X 2)⁻¹ * (X 1) * (X 3)⁻¹) * ((X 4)) * ((X 2)⁻¹ * (X 1) * (X 3)⁻¹)⁻¹ * ((X 0))⁻¹) = 1
    have hw : (((X 2)⁻¹ * (X 1) * (X 3)⁻¹) * ((X 4)) * ((X 2)⁻¹ * (X 1) * (X 3)⁻¹)⁻¹ * ((X
        0))⁻¹) = ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹ * ((X 4) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 0)⁻¹
        * (1))))))))) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v41
    change ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹ * ((X 5) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 4)⁻¹ *
        (1))))))))) = 1 at v
    change (((X 2)⁻¹ * (X 1) * (X 3)⁻¹) * ((X 5)) * ((X 2)⁻¹ * (X 1) * (X 3)⁻¹)⁻¹ * ((X 4))⁻¹) = 1
    have hw : (((X 2)⁻¹ * (X 1) * (X 3)⁻¹) * ((X 5)) * ((X 2)⁻¹ * (X 1) * (X 3)⁻¹)⁻¹ * ((X
        4))⁻¹) = ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹ * ((X 5) * ((X 3) * ((X 1)⁻¹ * ((X 2) * ((X 4)⁻¹
        * (1))))))))) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v69
    change ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 1)⁻¹ * ((X 6)⁻¹ * ((X 2) *
        (1))))))))) = 1 at v
    change (((X 2)⁻¹ * (X 1) * (X 3)⁻¹) * ((X 0)) * ((X 2)⁻¹ * (X 1) * (X 3)⁻¹)⁻¹ * ((X 2)⁻¹ *
        (X 6) * (X 2))⁻¹) = 1
    have hw : (((X 2)⁻¹ * (X 1) * (X 3)⁻¹) * ((X 0)) * ((X 2)⁻¹ * (X 1) * (X 3)⁻¹)⁻¹ * ((X 2)⁻¹
        * (X 6) * (X 2))⁻¹) = ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹ * ((X 0) * ((X 3) * ((X 1)⁻¹ * ((X
        6)⁻¹ * ((X 2) * (1))))))))) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v59
    change ((X 10) * ((X 17) * ((X 10)⁻¹ * ((X 17)⁻¹ * (1))))) = 1 at v
    change (((X 10)) * ((X 17)) * ((X 10))⁻¹ * ((X 17))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v42
    change ((X 1) * ((X 5) * ((X 1)⁻¹ * ((X 6)⁻¹ * (1))))) = 1 at v
    change (((X 1)) * ((X 5)) * ((X 1))⁻¹ * ((X 6))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v33
    change ((X 1) * ((X 4) * ((X 1)⁻¹ * ((X 4)⁻¹ * (1))))) = 1 at v
    change (((X 1)) * ((X 4)) * ((X 1))⁻¹ * ((X 4))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v70
    change ((X 5) * ((X 6) * ((X 5)⁻¹ * ((X 6)⁻¹ * (1))))) = 1 at v
    change (((X 5)) * ((X 6)) * ((X 5))⁻¹ * ((X 6))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v6
    change ((X 17) * ((X 17) * ((X 17) * ((X 0)⁻¹ * (1))))) = 1 at v
    change (((X 17)) * ((X 17)) * ((X 17)) * ((X 0))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v71
    change (1:G) = 1 at v
    change (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = 1
    have hw : (((X 0)) * ((X 0)) * ((X 0)) * ((X 0) * (X 0) * (X 0))⁻¹) = (1) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v81
    change ((X 0) * ((X 0) * ((X 0) * ((X 17) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ *
        (1))))))))) = 1 at v
    change (((X 0) * (X 0) * (X 0)) * ((X 17)) * ((X 0) * (X 0) * (X 0)) * ((X 1))⁻¹) = 1
    have hw : (((X 0) * (X 0) * (X 0)) * ((X 17)) * ((X 0) * (X 0) * (X 0)) * ((X 1))⁻¹) = ((X
        0) * ((X 0) * ((X 0) * ((X 17) * ((X 0) * ((X 0) * ((X 0) * ((X 1)⁻¹ * (1))))))))) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v82
    change ((X 1) * ((X 1) * ((X 1) * (1)))) = 1 at v
    change (((X 1)) * ((X 1)) * ((X 1))) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v71
    change (1:G) = 1 at v
    change (((X 0)) * ((X 5))⁻¹ * ((X 0))⁻¹ * ((X 0) * (X 5)⁻¹ * (X 0)⁻¹)⁻¹) = 1
    have hw : (((X 0)) * ((X 5))⁻¹ * ((X 0))⁻¹ * ((X 0) * (X 5)⁻¹ * (X 0)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v159
    change ((X 12) * ((X 5)⁻¹ * ((X 12)⁻¹ * ((X 5) * (1))))) = 1 at v
    change (((X 12)) * ((X 5))⁻¹ * ((X 12))⁻¹ * ((X 5))) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v175
    change ((X 12) * ((X 0) * ((X 12)⁻¹ * ((X 0)⁻¹ * (1))))) = 1 at v
    change (((X 12)) * ((X 0)) * ((X 12))⁻¹ * ((X 0))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v187
    change ((X 10) * ((X 4) * ((X 10)⁻¹ * ((X 4)⁻¹ * (1))))) = 1 at v
    change (((X 10)) * ((X 4)) * ((X 10))⁻¹ * ((X 4))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v194
    change ((X 10) * ((X 5) * ((X 10)⁻¹ * ((X 5)⁻¹ * (1))))) = 1 at v
    change (((X 10)) * ((X 5)) * ((X 10))⁻¹ * ((X 5))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v217
    change ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹ * ((X 12) * ((X 3) * ((X 1)⁻¹ * ((X 13)⁻¹ * ((X 2) *
        (1))))))))) = 1 at v
    change (((X 2)⁻¹ * (X 1) * (X 3)⁻¹) * ((X 12)) * ((X 2)⁻¹ * (X 1) * (X 3)⁻¹)⁻¹ * ((X 2)⁻¹ *
        (X 13) * (X 2))⁻¹) = 1
    have hw : (((X 2)⁻¹ * (X 1) * (X 3)⁻¹) * ((X 12)) * ((X 2)⁻¹ * (X 1) * (X 3)⁻¹)⁻¹ * ((X
        2)⁻¹ * (X 13) * (X 2))⁻¹) = ((X 2)⁻¹ * ((X 1) * ((X 3)⁻¹ * ((X 12) * ((X 3) * ((X 1)⁻¹
        * ((X 13)⁻¹ * ((X 2) * (1))))))))) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v218
    change ((X 1) * ((X 2) * ((X 1)⁻¹ * ((X 7)⁻¹ * (1))))) = 1 at v
    change (((X 1)) * ((X 2)) * ((X 1))⁻¹ * ((X 7))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v0
    change ((X 2) * ((X 0) * ((X 2)⁻¹ * ((X 0)⁻¹ * (1))))) = 1 at v
    change (((X 2)) * ((X 0)) * ((X 2))⁻¹ * ((X 0))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v219
    change ((X 1) * ((X 8) * ((X 1)⁻¹ * ((X 9)⁻¹ * (1))))) = 1 at v
    change (((X 1)) * ((X 8)) * ((X 1))⁻¹ * ((X 9))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v230
    change ((X 2) * ((X 7) * ((X 2)⁻¹ * ((X 21)⁻¹ * (1))))) = 1 at v
    change (((X 2)) * ((X 7)) * ((X 2))⁻¹ * ((X 21))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v231
    change ((X 9) * ((X 8) * ((X 9)⁻¹ * ((X 21)⁻¹ * (1))))) = 1 at v
    change (((X 9)) * ((X 8)) * ((X 9))⁻¹ * ((X 21))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v227
    change ((X 8) * ((X 7) * ((X 8)⁻¹ * ((X 7)⁻¹ * (1))))) = 1 at v
    change (((X 8)) * ((X 7)) * ((X 8))⁻¹ * ((X 7))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v233
    change ((X 2) * ((X 8) * ((X 2)⁻¹ * ((X 8)⁻¹ * (1))))) = 1 at v
    change (((X 2)) * ((X 8)) * ((X 2))⁻¹ * ((X 8))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v31
    change ((X 2) * ((X 4) * ((X 2)⁻¹ * ((X 4)⁻¹ * (1))))) = 1 at v
    change (((X 2)) * ((X 4)) * ((X 2))⁻¹ * ((X 4))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v234
    change ((X 2) * ((X 5) * ((X 2)⁻¹ * ((X 5)⁻¹ * (1))))) = 1 at v
    change (((X 2)) * ((X 5)) * ((X 2))⁻¹ * ((X 5))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v235
    change ((X 7) * ((X 5) * ((X 7)⁻¹ * ((X 5)⁻¹ * (1))))) = 1 at v
    change (((X 7)) * ((X 5)) * ((X 7))⁻¹ * ((X 5))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v
  · have v := v71
    change (1:G) = 1 at v
    change (((X 12))⁻¹ * ((X 2)⁻¹ * (X 13) * (X 2))⁻¹ * ((X 6))⁻¹ * ((X 12)⁻¹ * (X 2)⁻¹ * (X
        13)⁻¹ * (X 2) * (X 6)⁻¹)⁻¹) = 1
    have hw : (((X 12))⁻¹ * ((X 2)⁻¹ * (X 13) * (X 2))⁻¹ * ((X 6))⁻¹ * ((X 12)⁻¹ * (X 2)⁻¹ * (X
        13)⁻¹ * (X 2) * (X 6)⁻¹)⁻¹) = (1) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v266
    change ((X 12)⁻¹ * ((X 2)⁻¹ * ((X 13)⁻¹ * ((X 2) * ((X 6)⁻¹ * ((X 12) * ((X 2)⁻¹ * ((X 13)
        * ((X 2) * (1)))))))))) = 1 at v
    change (((X 12)⁻¹ * (X 2)⁻¹ * (X 13)⁻¹ * (X 2) * (X 6)⁻¹) * ((X 12)) * ((X 2)⁻¹ * (X 13) *
        (X 2))) = 1
    have hw : (((X 12)⁻¹ * (X 2)⁻¹ * (X 13)⁻¹ * (X 2) * (X 6)⁻¹) * ((X 12)) * ((X 2)⁻¹ * (X 13)
        * (X 2))) = ((X 12)⁻¹ * ((X 2)⁻¹ * ((X 13)⁻¹ * ((X 2) * ((X 6)⁻¹ * ((X 12) * ((X 2)⁻¹ *
        ((X 13) * ((X 2) * (1)))))))))) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v71
    change (1:G) = 1 at v
    change (((X 2))⁻¹ * ((X 6)) * ((X 2)) * ((X 2)⁻¹ * (X 6) * (X 2))⁻¹) = 1
    have hw : (((X 2))⁻¹ * ((X 6)) * ((X 2)) * ((X 2)⁻¹ * (X 6) * (X 2))⁻¹) = (1) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v71
    change (1:G) = 1 at v
    change (((X 2)⁻¹ * (X 6) * (X 2)) * ((X 10)) * ((X 2)⁻¹ * (X 6) * (X 2))⁻¹ * ((X 2)⁻¹ * (X
        6) * (X 2) * (X 10) * (X 2)⁻¹ * (X 6)⁻¹ * (X 2))⁻¹) = 1
    have hw : (((X 2)⁻¹ * (X 6) * (X 2)) * ((X 10)) * ((X 2)⁻¹ * (X 6) * (X 2))⁻¹ * ((X 2)⁻¹ *
        (X 6) * (X 2) * (X 10) * (X 2)⁻¹ * (X 6)⁻¹ * (X 2))⁻¹) = (1) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v287
    change ((X 2)⁻¹ * ((X 6) * ((X 2) * ((X 10) * ((X 2)⁻¹ * ((X 6)⁻¹ * ((X 2) * ((X 10) * ((X
        2)⁻¹ * ((X 6) * ((X 2) * ((X 10)⁻¹ * ((X 2)⁻¹ * ((X 6)⁻¹ * ((X 2) * ((X 10)⁻¹ *
        (1))))))))))))))))) = j at v
    have hz : (X 10)⁻¹ = X 10 := inv_eq_of_mul_eq_one_right hinv
    have ho : (((X 2)⁻¹ * (X 6) * (X 2) * (X 10) * (X 2)⁻¹ * (X 6)⁻¹ * (X 2)) * ((X 10)) * ((X
        2)⁻¹ * (X 6) * (X 2) * (X 10) * (X 2)⁻¹ * (X 6)⁻¹ * (X 2))⁻¹ * ((X 10))⁻¹) = j := by
      simpa only [mul_assoc,mul_one,mul_inv_rev,inv_inv,hz] using v
    change (((X 2)⁻¹ * (X 6) * (X 2) * (X 10) * (X 2)⁻¹ * (X 6)⁻¹ * (X 2)) * ((X 10))⁻¹ * ((X
        2)⁻¹ * (X 6) * (X 2) * (X 10) * (X 2)⁻¹ * (X 6)⁻¹ * (X 2)) * ((X 10))⁻¹) = j
    simpa only [mul_inv_rev,inv_inv,hz,mul_assoc] using ho
  · have v := v294
    change ((X 12) * ((X 5)⁻¹ * ((X 0) * ((X 5) * ((X 0)⁻¹ * (1)))))) = 1 at v
    change (((X 12)) * ((X 5))⁻¹ * ((X 0) * (X 5)⁻¹ * (X 0)⁻¹)⁻¹) = 1
    have hw : (((X 12)) * ((X 5))⁻¹ * ((X 0) * (X 5)⁻¹ * (X 0)⁻¹)⁻¹) = ((X 12) * ((X 5)⁻¹ * ((X
        0) * ((X 5) * ((X 0)⁻¹ * (1)))))) := by
      simp [mul_assoc]
    exact hw.trans v
  · have v := v297
    change ((X 8) * ((X 7) * ((X 21)⁻¹ * (1)))) = 1 at v
    change (((X 8)) * ((X 7)) * ((X 21))⁻¹) = 1
    simpa only [mul_assoc,mul_one] using v

#print axioms transfer_exact

end MIPStar.Connes.Braid
