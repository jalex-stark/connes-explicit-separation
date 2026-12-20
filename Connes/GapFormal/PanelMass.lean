import Connes.GapFormal.PanelSquare

/-! sec:packed. Total divisor and loss of a fixed panel of prompts. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Panel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open Passage
open Incidence (Pairing Design Label)

/-- Coefficient allowance for the first player's four charges (sec:packed). -/
def capA := Charges.divisor (54*32) (54*28) (54*11) (43*11)
/-- Coefficient allowance for the second player's four charges (sec:packed). -/
def capB := Charges.divisor (66*33) (66*22) (66*10) (49*10)
/-- Total allowance including the merged comparison and both players (sec:packed). -/
def divisor : ℝ := squareDivisor + (2^2/(33*32) + capA + capB)

/-- Check the strict rational bound on the total allowance (sec:packed). -/
lemma arithmetic : divisor < 4773/65536 := by
  norm_num [divisor,squareDivisor,capA,capB,Charges.divisor]

variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
    (Zed : Board Label A B ι κ) (v : ι × κ → ℂ)
    (J : Projectors A ι) (L : Projectors B κ)
    (M : Projectors B κ) (N : Projectors A ι)
    (R : Fin 3 → Projectors B κ) (H : Fin 3 → Projectors A ι)
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V) (d : Fiber P.twist T.ask T.scheme)
    (e : Fiber P.twist S.ask S.scheme) {δ : ℝ}

/-- Weighted local loss for the first player (sec:packed). -/
def amountA := (localA T Zed v J M R).due (54*32) (54*28) (54*11) (43*11)
/-- Weighted local loss for the second player (sec:packed). -/
def amountB := (localB S Zed v L N H).due (66*33) (66*22) (66*10) (49*10)

/-- Total weighted loss for a fixed family of prompt measurements (sec:packed). -/
def mass := squareMass T S Zed v G P +
  ((33*32)*score T S Zed v + amountA T Zed v J M R + amountB S Zed v L N H)

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Combine all weighted payments under the common divisor (sec:packed). -/
lemma fullPaid :
    Paid (blade T S Zed v G P + (2*√(score T S Zed v) +
        (localA T Zed v J M R).total + (localB S Zed v L N H).total))
      (mass T S Zed v J L M N R H G P) divisor := by
  have a := valid_normal T J Zed.row2 Zed.col1 M R v
  have b := valid_inverse S L Zed.col2 Zed.row1 N H v
  have c : 0 ≤ score T S Zed v := event_nn _ _ _ _
  exact (squarePaid T S Zed v G P).plus
    (((Paid.single (by norm_num : (0:ℝ) < 33*32) c (le_refl 2)).plus
      (Charges.paid a (a:=54*32) (b:=54*28) (c:=54*11) (d:=43*11)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))).plus
      (Charges.paid b (a:=66*33) (b:=66*22) (c:=66*10) (d:=49*10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)))

include d e in
/-- Obtain the old gap divided by 4900 from the normalized weighted loss (sec:packed). -/
theorem raw (h : Prior T.ask S.ask T.report S.report δ) :
    δ/4900*N₂ v ≤ mass T S Zed v J L M N R H G P / 65536 := by
  have a := (fullPaid T S Zed v J L M N R H G P).close
    (complete_price T S Zed v J L M N R H G P d e h)
    (le_trans arithmetic.le (by norm_num : (4773:ℝ)/65536 ≤ 4900/65536))
  linarith only [a]

#print axioms arithmetic
#print axioms raw
end MIPStar.GapFormal.ScalePrice.Panel
