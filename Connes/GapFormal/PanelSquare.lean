import Connes.GapFormal.PanelDues

/-! sec:packed. The probability weights of the seven square edges. -/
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

/-- Sum of the seven squared prices divided by their integer weights (sec:packed). -/
def squareDivisor : ℝ :=
  (2935/1000)^2/(33*49) +
  ((2950/1000)^2/(74*49) +
  ((2950/1000)^2/(74*32) +
  ((2950/1000)^2/(74*48) +
  ((2935/1000)^2/(33*48) +
  ((2935/1000)^2/(43*48) +
  ((2935/1000)^2/(43*32)))))))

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

/-- Weighted loss on the seven square comparisons (sec:packed). -/
def squareMass :=
  (33*49)*Tile.e12 (word T S) (word S T) Zed v +
  ((74*49)*Tile.e32 G P (word T S) (word S T) Zed v +
  ((74*32)*Tile.e31 G P (word T S) (word S T) Zed v +
  ((74*48)*Tile.e33 G P (word T S) (word S T) Zed v +
  ((33*48)*Tile.e13 (word T S) (word S T) Zed v +
  ((43*48)*Tile.e23 (word T S) (word S T) Zed v +
  ((43*32)*Tile.e21 (word T S) (word S T) Zed v))))))

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq V] [DecidableEq I] [DecidableEq O] [DecidableEq C] in
/-- Apply weighted Cauchy to pay for the Fourier comparison (sec:packed). -/
lemma squarePaid :
    Paid (blade T S Zed v G P) (squareMass T S Zed v G P) squareDivisor := by
  have a12 : 0 ≤ Tile.e12 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b12 := Paid.single (by norm_num : (0:ℝ) < 33*49) a12 (le_refl (2935/1000))
  have a32 : 0 ≤ Tile.e32 G P (word T S) (word S T) Zed v := by
    exact Draw.nn _ (fun _ => event_nn _ _ _ _)
  have b32 := Paid.single (by norm_num : (0:ℝ) < 74*49) a32 (le_refl (2950/1000))
  have a31 : 0 ≤ Tile.e31 G P (word T S) (word S T) Zed v := by
    exact Draw.nn _ (fun _ => event_nn _ _ _ _)
  have b31 := Paid.single (by norm_num : (0:ℝ) < 74*32) a31 (le_refl (2950/1000))
  have a33 : 0 ≤ Tile.e33 G P (word T S) (word S T) Zed v := by
    exact Draw.nn _ (fun _ => event_nn _ _ _ _)
  have b33 := Paid.single (by norm_num : (0:ℝ) < 74*48) a33 (le_refl (2950/1000))
  have a13 : 0 ≤ Tile.e13 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b13 := Paid.single (by norm_num : (0:ℝ) < 33*48) a13 (le_refl (2935/1000))
  have a23 : 0 ≤ Tile.e23 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b23 := Paid.single (by norm_num : (0:ℝ) < 43*48) a23 (le_refl (2935/1000))
  have a21 : 0 ≤ Tile.e21 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b21 := Paid.single (by norm_num : (0:ℝ) < 43*32) a21 (le_refl (2935/1000))
  simp only [blade,Tile.budget,Tile.payment,BridgePath.bill,zero_add]
  exact b12.plus (b32.plus (b31.plus (b33.plus (b13.plus (b23.plus (b21))))))

#print axioms squarePaid
end MIPStar.GapFormal.ScalePrice.Panel
