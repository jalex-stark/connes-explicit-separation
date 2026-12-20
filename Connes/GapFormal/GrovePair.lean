import Connes.GapFormal.PairTurn

/-! Dinur/paper/costgrove.tex. The unsuccessful part of a
successful label is the pairing with the opposite mean mismatch. -/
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

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

/-- Cost of a successful label disagreeing with the opposite point readout (sec:grove). -/
def badPred (R : Scan F κ) := ∑ a, pair v (m.success a) (missLabel R f a)
/-- Mean prediction error over both orientations (sec:grove). -/
def err₂ := (badPred v m R + badPred (reverse v) n S)/2
/-- Mean physical failure over both players (sec:grove). -/
def fail₂ := (pair v m.failure 1 + pair v 1 n.failure)/2
/-- Mean residual over both players (sec:grove). -/
def res₂ := (pair v m.W 1 + pair v 1 n.W)/2

/-- The successful label disagreement cost is nonnegative (sec:grove). -/
lemma bad_pos (R : Scan F κ) : 0 ≤ badPred v m R :=
  sum_nonneg fun a _ => pair_nn v (m.success_pos a) (sub_nonneg.mpr (prediction_cap R f a))

include n in
/-- The opposite dual deficit paired with success is paid by disagreement (sec:grove). -/
lemma cross : pair v m.good n.H ≤ badPred v m R := by
  rw [Player.good,pair_sum_l]
  exact sum_le_sum fun a _ => pair_le_r v (m.success_pos a) (n.H_le a)

/-- Compare the local fallback action to the opposite dual (sec:grove). -/
lemma fallback_cross :
    pair v (m.T₀*m.Z) 1 ≤ pair v m.T₀ n.Z := by
  have q := pair_le_r v m.t0_pos n.fallback
  rw [m.fallback_action,pair_smul_l,← pair_smul_r]
  exact q

/-- Charge both local cubic terms to the two opposite deficits (sec:grove). -/
theorem orientation :
    pair v (m.good*m.H) 1 + pair v 1 (n.good*n.H) ≤
      pair v m.good n.H + pair v m.H n.good := by
  have e := cubic v m.Z_pos n.Z_pos
  have d := cubic (reverse v) n.Z_pos m.Z_pos
  have p := fallback_cross v m n
  have q := fallback_cross (reverse v) n m
  simp only [flip_pair] at d q
  have g : m.good = m.Z^2-(1/4:ℝ) • m.T₀ := eq_sub_of_add_eq m.square.symm
  have h : n.good = n.Z^2-(1/4:ℝ) • n.T₀ := eq_sub_of_add_eq n.square.symm
  simp only [g,h,Player.H,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
    pair_sub_l,pair_sub_r,pair_smul_l,pair_smul_r]
  linarith only [e,d,p,q]

/-- Bound physical failure by the residual and the prediction error correction (sec:grove). -/
theorem failure_price : fail₂ v m n ≤ res₂ v m n + 106/100*err₂ v m n := by
  have a := pair_le_l v m.excess (zero_le_one (α:=Op κ))
  have b := pair_le_r v (zero_le_one (α:=Op ι)) n.excess
  have c := cross v m n
  have d := cross (reverse v) n m
  rw [flip_pair] at d
  rw [pair_sub_l,pair_smul_l] at a
  rw [pair_sub_r,pair_smul_r] at b
  unfold fail₂ res₂ err₂
  linarith only [a,b,c,d,orientation v m n]

#print axioms orientation
#print axioms failure_price
end Grove
end MIPStar.GapFormal.ScalePrice
