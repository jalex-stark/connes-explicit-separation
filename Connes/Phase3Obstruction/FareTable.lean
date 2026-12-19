import Connes.RootSOS.Balance
import Connes.RootSOS.Join
import Connes.RootSOS.Table

/-! Average the squared cost of the weighted site comparison.
The table uses the same counts and paths as RootSOS.UnsignedFee.
The untrusted row totals are recomputed from RootSOS.cert in the kernel. -/

namespace MIPStar.Connes.Phase3Obstruction.Fare
open RootSOS RootSOS.Witness

def fee (code n : ℕ) := 3500*RootSOS.fare unsignedCost code n + 1000*n

def charge (i j : ℕ) := cert.weight i j * fee (cert.path i j) (cert.count i j)^2

private def rowTotals : List ℕ :=
  [692273857500000, 695354019750000, 646286734500000, 653113634000000, 649366896750000,
   607126511000000, 564080904500000, 695289350750000, 593559829500000, 802794537000000,
   724768275750000, 832273462000000, 783730213000000, 802147730500000, 765365797000000,
   698021002000000, 756505700500000, 679656586000000, 787673250000000, 822085573500000,
   776464500000000, 626153405500000, 805066207500000, 614944655500000, 210909360000000,
   203029821500000, 187052407000000, 173832009500000, 143890032500000, 150118724500000,
   108436202500000, 91312263500000, 108579870500000, 59091045500000, 78544248500000,
   48519196500000, 1170029439250000, 1037264101250000, 911725557000000, 1121581517500000,
   1001129050750000, 1271448432000000, 1073572250500000, 896107956250000, 1110029523250000,
   1137606059250000, 1145347871500000, 876480214000000, 1005560483750000, 1103518674750000,
   1061386418500000, 942483078250000, 993891626750000, 1189069153500000, 1245545191000000,
   940939939250000, 1160306917250000, 941637106250000, 947506983750000, 1172916673000000,
   914672825500000, 708883358250000, 816210410750000, 929921600750000, 827424628750000,
   888489376000000, 894935278500000, 799427216750000, 713398539750000, 822741565000000,
   1020316029250000, 789873301250000, 838948468000000, 867809792500000, 949790586750000,
   795248512750000, 836560822250000, 848026077500000, 1036342984000000, 868765253250000,
   874757070500000, 847462487500000, 865134243250000, 946677551750000, 390217730000000,
   415437895500000, 347721496000000, 427404432000000, 333370054500000, 367376083500000,
   932250840000000, 961289223000000, 849175213500000, 903106030000000, 812974542000000,
   851376362000000, 1502601443500000, 1060203645000000, 1376982899500000, 1706079865000000,
   1121411369500000, 1319755417500000, 1184095809500000, 1247432265500000, 1416502423500000,
   1512511126500000, 1053652619000000, 1357773853500000, 1801695321000000, 1405491367500000,
   1409391875500000, 1197705949000000, 1471575095500000, 1043610264500000, 1640619151000000,
   1504056631500000, 1465178458500000, 1111333343500000, 1264787685000000, 1241376304000000,
   208313208000000]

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
    tally (fun i => rowTotals.getD i 0) 121 = 105012157309000000 := by decide +kernel

/-- The sum of the squared charges at all sites, with certificate weights. -/
theorem squares :
    (∑ i : Idx, ∑ j : Idx, (charge i j : ℝ)) = 105012157309000000 := by
  have e (i : Idx) : tally (charge i) 121 = rowTotals.getD i 0 :=
    eq_of_beq (done fees_0_121 i)
  have t : (∑ i : Idx, ∑ j : Idx, charge i j) = 105012157309000000 := by
    rw [← all_totals, tally_eq]
    exact Finset.sum_congr rfl fun i _ => (tally_eq _ _).symm.trans (e i)
  exact_mod_cast t

#print axioms squares
end MIPStar.Connes.Phase3Obstruction.Fare
