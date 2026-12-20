import Connes.GapFormal.ResidualEnergy

/-! Dinur/paper/costscaleprice.tex joint cost. Average the two
orientations before charging for any compression of the opposite side. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)


open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))

/-- Mean residual energy over both orientations (sec:scaleprice). -/
def energy₂ :=
  (energy (S₁) (base v n) + energy (S₂) (base (reverse v) m))/2

/-- The oriented budget dominates the point discrepancy (sec:scaleprice). -/
lemma gap_work : gapCost v (S₁) (S₂) ≤ work v M N m :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (pair_nn v m.N_pos (Player.primary_pos _)))

/-- The averaged budget after subtracting residual variance is nonnegative (sec:scaleprice). -/
lemma nonneg_work : 0 ≤ 2*e.rawP M N v-2*vW v M N m n := by
  rw [← active_split]
  exact div_nonneg (add_nonneg (work_nn ..) (work_nn ..)) (by norm_num)

/-- Bound energy using residual variance, ordinary loss and prediction error (sec:scaleprice). -/
theorem energy_price : energy₂ v M N m n ≤ vW v M N m n +
    (√(2*e.rawP M N v-2*vW v M N m n) + √(6*err₂ v m n))^2 := by
  have a := energy_bound v M N n
  have b := energy_bound (reverse v) N M m
  have r := root_two (gap_nn (e:=e) v M N) (compressed_nn v n)
    (gap_nn (e:=e) (reverse v) N M) (compressed_nn (reverse v) m)
  have c := div_le_div_of_nonneg_right
    (add_le_add (gap_work v M N m) (gap_work (reverse v) N M n)) (by norm_num : (0:ℝ) ≤ 2)
  rw [active_split] at c
  simp only [flip_pair] at b r
  have j := (sqrt_le_iff.mp (r.trans
    (add_le_add (sqrt_le_sqrt c) (sqrt_le_sqrt (mass_price v m n))))).2
  unfold energy₂ vW
  unfold vW at j
  linarith only [a,b,j]

#print axioms nonneg_work
#print axioms energy_price
end Grove
end MIPStar.GapFormal.ScalePrice
