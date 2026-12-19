import Connes.RootSOS.Balance
import Connes.RootSOS.Join
import Connes.RootSOS.Table

/-! Compare the precision of the rotation and shear laws at a 1 to 36 ratio. Price each oriented triangle separately, in eighth-tolerance units. The path decoder and kernel
verification follow RootSOS.Words and RootSOS.UnsignedFee. All row totals
computed by the external script are checked against the original certificate. -/
namespace MIPStar.Connes.Phase3Obstruction.Ray
open RootSOS RootSOS.Witness

def kind (i : Fin 6) : ℕ × ℕ × ℕ :=
  match i.val with
  | 0 => (36,36,0)
  | 1 => (36,36,44)
  | 2 => (44,36,36)
  | 3 => (44,48,0)
  | 4 => (36,36,0)
  | _ => (36,48,54)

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
  [750144764, 753406568, 852374560, 827255968, 874263168,
   733679036, 668199140, 868226400, 806404272, 1215859776,
   1103927232, 1138255772, 339854816, 352453912, 353243392,
   373311448, 321179800, 279772904, 295348136, 316952584,
   387489288, 307532200, 329154472, 288523472, 145151928,
   138365856, 150805796, 104984832, 107090272, 88707556,
   83681916, 78355712, 94378456, 88020724, 92531268,
   75013136, 728906762, 647432864, 624081380, 745234226,
   511361736, 453584316, 438780852, 481686180, 548805600,
   439138904, 462562772, 477809560, 706705030, 607962128,
   600705144, 675737418, 621176960, 599711800, 643951376,
   583000324, 390599500, 404562696, 358791452, 412209792,
   358065892, 316698892, 314510744, 332342832, 548832556,
   541867984, 530366032, 518477384, 637716662, 517987920,
   586688576, 563843674, 426772836, 363375356, 370474976,
   393978012, 435739472, 346748068, 412567828, 388482764,
   636031706, 569520796, 537449392, 683589914, 172035272,
   165693496, 164831848, 164526876, 139268656, 141015056,
   236396216, 244259880, 238746268, 248414480, 221778176,
   235626096, 811647100, 567678336, 797502604, 863845280,
   616870100, 766073184, 657974344, 661639776, 643829564,
   711342176, 543283020, 619548636, 780334132, 680554840,
   669742004, 562575748, 796574364, 553190968, 942875952,
   796577380, 776627624, 732441956, 677566512, 685277100,
   404624832]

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
    tally (fun i => rowTotals.getD i 0) 121 = 59973319424 := by decide +kernel

/-- The oriented charges across all cells, with exact integer weights. -/
theorem total :
    (∑ i : Idx, ∑ j : Idx, (charge i j : ℝ)) = 59973319424 := by
  have e (i : Idx) : tally (charge i) 121 = rowTotals.getD i 0 :=
    eq_of_beq (done fees_0_121 i)
  have t : (∑ i : Idx, ∑ j : Idx, charge i j) = 59973319424 := by
    rw [← all_totals, tally_eq]
    exact Finset.sum_congr rfl fun i _ => (tally_eq _ _).symm.trans (e i)
  exact_mod_cast t

#print axioms total
end MIPStar.Connes.Phase3Obstruction.Ray
