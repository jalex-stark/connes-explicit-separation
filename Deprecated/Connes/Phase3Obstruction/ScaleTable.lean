import Connes.RootSOS.Balance
import Connes.RootSOS.Join
import Connes.RootSOS.Table
import Deprecated.Connes.RootSOS.Costs

/-! Price each oriented triangle separately. The path decoder and kernel
verification follow RootSOS.Words and RootSOS.UnsignedFee. All row totals
computed by the external script are checked against the original certificate. -/
namespace MIPStar.Connes.Phase3Obstruction.Scale
open RootSOS RootSOS.Witness

def kind (i : Fin 6) : ℕ × ℕ × ℕ :=
  match i.val with
  | 0 => (1,1,0)
  | 1 => (1,1,9)
  | 2 => (9,1,1)
  | 3 => (9,13,0)
  | 4 => (1,1,0)
  | _ => (1,13,19)

def C (i : Fin 6) : ℕ → ℕ
  | 0 => (kind i).1
  | 1 => (kind i).2.1
  | 2 => (kind i).2.2
  | 3 => (kind i).2.1 + (kind i).2.2
  | 4 => (kind i).1 + (kind i).2.2
  | _ => (kind i).1 + (kind i).2.1 + (kind i).2.2

def price (t : ℕ) := C (Fin.ofNat 6 (t % 64 / 6)) (t % 64 % 6)

def bill (code : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => price (code % 8192) + bill (code >>> 13) n

def charge (i j : ℕ) := (cert.coeff i j).natAbs * bill (cert.path i j) (cert.count i j)

private def rowTotals : List ℕ :=
  [49806524, 38742128, 185770300, 88973458, 173031028,
   57747906, 46686640, 37197040, 171459472, 139603546,
   239163892, 77184642, 28735896, 64467822, 40605892,
   79296608, 17407310, 14098264, 13833476, 16592454,
   83911328, 35762170, 57134542, 24548922, 8952088,
   25184186, 16875566, 21448092, 6372102, 7235186,
   6616466, 2789032, 19930446, 11099684, 16698238,
   2855386, 157611877, 68493699, 67613510, 164482866,
   116281841, 51504526, 48314762, 113054070, 106639960,
   29437724, 26941677, 89440355, 167422965, 68691263,
   62860529, 167564368, 59801040, 50200040, 58483416,
   58892649, 28303755, 21913156, 19137137, 24902907,
   24540987, 17489037, 16613704, 20701187, 57945831,
   44978864, 49216692, 56791964, 152922142, 50513605,
   58755121, 136903699, 85844031, 23426411, 24619466,
   76326202, 95361252, 45595818, 45032128, 86259339,
   153790296, 65881226, 65835067, 164779419, 26385362,
   25111936, 29400048, 29812156, 9986776, 16713886,
   29880466, 25260190, 40049798, 35254680, 29454786,
   30036936, 103523180, 80325946, 193173354, 140461850,
   104443080, 177199794, 37995544, 41925086, 48955914,
   40777736, 37393160, 45358936, 48815372, 38694460,
   36958244, 41784288, 55042594, 26931038, 225093152,
   134938290, 134143474, 185341066, 68711062, 85303880,
   44577312]

private def feeTest (i : ℕ) :=
  tally (charge i) 121 == rowTotals.getD i 0

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem fees_0_3 : part feeTest 0 3 = true :=
  by decide +kernel

private theorem fees_3_4 : part feeTest 3 4 = true :=
  by decide +kernel

private theorem fees_0_7 : part feeTest 0 7 = true :=
  stitch feeTest 0 3 3 4 7 fees_0_3 fees_3_4 rfl rfl

private theorem fees_7_4 : part feeTest 7 4 = true :=
  by decide +kernel

private theorem fees_11_4 : part feeTest 11 4 = true :=
  by decide +kernel

private theorem fees_7_8 : part feeTest 7 8 = true :=
  stitch feeTest 7 4 11 4 8 fees_7_4 fees_11_4 rfl rfl

private theorem fees_0_15 : part feeTest 0 15 = true :=
  stitch feeTest 0 7 7 8 15 fees_0_7 fees_7_8 rfl rfl

private theorem fees_15_3 : part feeTest 15 3 = true :=
  by decide +kernel

private theorem fees_18_4 : part feeTest 18 4 = true :=
  by decide +kernel

private theorem fees_15_7 : part feeTest 15 7 = true :=
  stitch feeTest 15 3 18 4 7 fees_15_3 fees_18_4 rfl rfl

private theorem fees_22_4 : part feeTest 22 4 = true :=
  by decide +kernel

private theorem fees_26_4 : part feeTest 26 4 = true :=
  by decide +kernel

private theorem fees_22_8 : part feeTest 22 8 = true :=
  stitch feeTest 22 4 26 4 8 fees_22_4 fees_26_4 rfl rfl

private theorem fees_15_15 : part feeTest 15 15 = true :=
  stitch feeTest 15 7 22 8 15 fees_15_7 fees_22_8 rfl rfl

private theorem fees_0_30 : part feeTest 0 30 = true :=
  stitch feeTest 0 15 15 15 30 fees_0_15 fees_15_15 rfl rfl

private theorem fees_30_3 : part feeTest 30 3 = true :=
  by decide +kernel

private theorem fees_33_4 : part feeTest 33 4 = true :=
  by decide +kernel

private theorem fees_30_7 : part feeTest 30 7 = true :=
  stitch feeTest 30 3 33 4 7 fees_30_3 fees_33_4 rfl rfl

private theorem fees_37_4 : part feeTest 37 4 = true :=
  by decide +kernel

private theorem fees_41_4 : part feeTest 41 4 = true :=
  by decide +kernel

private theorem fees_37_8 : part feeTest 37 8 = true :=
  stitch feeTest 37 4 41 4 8 fees_37_4 fees_41_4 rfl rfl

private theorem fees_30_15 : part feeTest 30 15 = true :=
  stitch feeTest 30 7 37 8 15 fees_30_7 fees_37_8 rfl rfl

private theorem fees_45_3 : part feeTest 45 3 = true :=
  by decide +kernel

private theorem fees_48_4 : part feeTest 48 4 = true :=
  by decide +kernel

private theorem fees_45_7 : part feeTest 45 7 = true :=
  stitch feeTest 45 3 48 4 7 fees_45_3 fees_48_4 rfl rfl

private theorem fees_52_4 : part feeTest 52 4 = true :=
  by decide +kernel

private theorem fees_56_4 : part feeTest 56 4 = true :=
  by decide +kernel

private theorem fees_52_8 : part feeTest 52 8 = true :=
  stitch feeTest 52 4 56 4 8 fees_52_4 fees_56_4 rfl rfl

private theorem fees_45_15 : part feeTest 45 15 = true :=
  stitch feeTest 45 7 52 8 15 fees_45_7 fees_52_8 rfl rfl

private theorem fees_30_30 : part feeTest 30 30 = true :=
  stitch feeTest 30 15 45 15 30 fees_30_15 fees_45_15 rfl rfl

private theorem fees_0_60 : part feeTest 0 60 = true :=
  stitch feeTest 0 30 30 30 60 fees_0_30 fees_30_30 rfl rfl

private theorem fees_60_3 : part feeTest 60 3 = true :=
  by decide +kernel

private theorem fees_63_4 : part feeTest 63 4 = true :=
  by decide +kernel

private theorem fees_60_7 : part feeTest 60 7 = true :=
  stitch feeTest 60 3 63 4 7 fees_60_3 fees_63_4 rfl rfl

private theorem fees_67_4 : part feeTest 67 4 = true :=
  by decide +kernel

private theorem fees_71_4 : part feeTest 71 4 = true :=
  by decide +kernel

private theorem fees_67_8 : part feeTest 67 8 = true :=
  stitch feeTest 67 4 71 4 8 fees_67_4 fees_71_4 rfl rfl

private theorem fees_60_15 : part feeTest 60 15 = true :=
  stitch feeTest 60 7 67 8 15 fees_60_7 fees_67_8 rfl rfl

private theorem fees_75_3 : part feeTest 75 3 = true :=
  by decide +kernel

private theorem fees_78_4 : part feeTest 78 4 = true :=
  by decide +kernel

private theorem fees_75_7 : part feeTest 75 7 = true :=
  stitch feeTest 75 3 78 4 7 fees_75_3 fees_78_4 rfl rfl

private theorem fees_82_4 : part feeTest 82 4 = true :=
  by decide +kernel

private theorem fees_86_4 : part feeTest 86 4 = true :=
  by decide +kernel

private theorem fees_82_8 : part feeTest 82 8 = true :=
  stitch feeTest 82 4 86 4 8 fees_82_4 fees_86_4 rfl rfl

private theorem fees_75_15 : part feeTest 75 15 = true :=
  stitch feeTest 75 7 82 8 15 fees_75_7 fees_82_8 rfl rfl

private theorem fees_60_30 : part feeTest 60 30 = true :=
  stitch feeTest 60 15 75 15 30 fees_60_15 fees_75_15 rfl rfl

private theorem fees_90_3 : part feeTest 90 3 = true :=
  by decide +kernel

private theorem fees_93_4 : part feeTest 93 4 = true :=
  by decide +kernel

private theorem fees_90_7 : part feeTest 90 7 = true :=
  stitch feeTest 90 3 93 4 7 fees_90_3 fees_93_4 rfl rfl

private theorem fees_97_4 : part feeTest 97 4 = true :=
  by decide +kernel

private theorem fees_101_4 : part feeTest 101 4 = true :=
  by decide +kernel

private theorem fees_97_8 : part feeTest 97 8 = true :=
  stitch feeTest 97 4 101 4 8 fees_97_4 fees_101_4 rfl rfl

private theorem fees_90_15 : part feeTest 90 15 = true :=
  stitch feeTest 90 7 97 8 15 fees_90_7 fees_97_8 rfl rfl

private theorem fees_105_4 : part feeTest 105 4 = true :=
  by decide +kernel

private theorem fees_109_4 : part feeTest 109 4 = true :=
  by decide +kernel

private theorem fees_105_8 : part feeTest 105 8 = true :=
  stitch feeTest 105 4 109 4 8 fees_105_4 fees_109_4 rfl rfl

private theorem fees_113_4 : part feeTest 113 4 = true :=
  by decide +kernel

private theorem fees_117_4 : part feeTest 117 4 = true :=
  by decide +kernel

private theorem fees_113_8 : part feeTest 113 8 = true :=
  stitch feeTest 113 4 117 4 8 fees_113_4 fees_117_4 rfl rfl

private theorem fees_105_16 : part feeTest 105 16 = true :=
  stitch feeTest 105 8 113 8 16 fees_105_8 fees_113_8 rfl rfl

private theorem fees_90_31 : part feeTest 90 31 = true :=
  stitch feeTest 90 15 105 16 31 fees_90_15 fees_105_16 rfl rfl

private theorem fees_60_61 : part feeTest 60 61 = true :=
  stitch feeTest 60 30 90 31 61 fees_60_30 fees_90_31 rfl rfl

private theorem fees_0_121 : part feeTest 0 121 = true :=
  stitch feeTest 0 60 60 61 121 fees_0_60 fees_60_61 rfl rfl

private theorem all_totals :
    tally (fun i => rowTotals.getD i 0) 121 = 7881146144 := by decide +kernel

/-- The oriented charges across all cells, with exact integer weights. -/
theorem total :
    (∑ i : Idx, ∑ j : Idx, (charge i j : ℝ)) = 7881146144 := by
  have e (i : Idx) : tally (charge i) 121 = rowTotals.getD i 0 :=
    eq_of_beq (done fees_0_121 i)
  have t : (∑ i : Idx, ∑ j : Idx, charge i j) = 7881146144 := by
    rw [← all_totals, tally_eq]
    exact Finset.sum_congr rfl fun i _ => (tally_eq _ _).symm.trans (e i)
  exact_mod_cast t

end MIPStar.Connes.Phase3Obstruction.Scale
