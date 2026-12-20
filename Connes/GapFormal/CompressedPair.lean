import Connes.GapFormal.GrovePair

/-! Dinur/paper/costgrove.tex. The 6L² bound for the change to
a compressed action, with both physical orientations. -/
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

/-- Sandwich the residual channel output by the retained effect (sec:grove). -/
def Player.compressed {S : Scan F ι} (l : Player S f) := l.N*L S l.W*l.N

/-- Mean cost of the two compressed actions (sec:grove). -/
def compression₂ := (pair v 1 n.compressed + pair v m.compressed 1)/2

/-- Pay for one compressed action using prediction errors in both orientations (sec:grove). -/
theorem charge_opposite :
    pair v 1 n.compressed ≤ 4*badPred v m R + 2*badPred (reverse v) n S := by
  have a : pair v m.good n.compressed ≤ 4*badPred v m R := by
    rw [Player.good,pair_sum_l,badPred,Finset.mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [← pair_smul_r]
    exact pair_le_r v (m.success_pos g) (n.paid_success g)
  have c := cross (reverse v) n m
  rw [flip_pair] at c
  have b := (pair_le_r v m.failure_pos n.paid_failure).trans (pair_le_l v m.stop n.good_pos)
  rw [Player.failure,pair_sub_l,pair_smul_l] at b
  unfold Player.compressed at *
  linarith only [a,b,c]

/-- The mean compressed cost is at most six times the prediction error (sec:grove). -/
theorem mass_price : compression₂ v m n ≤ 6*err₂ v m n := by
  have a := charge_opposite v m n
  have b := charge_opposite (reverse v) n m
  rw [flip_pair,show reverse (reverse v) = v from rfl] at b
  unfold compression₂ err₂
  linarith only [a,b]

/-- The stopping effect of the completed measurement is physical failure (sec:grove). -/
lemma stopped :
    Enlarge.stop m.measurement Option.isSome = m.failure := by
  simp [Enlarge.stop,Player.measurement]

/-- Game failure for the two completed measurements equals mean physical failure (sec:grove). -/
theorem actual_fail :
    Enlarge.fail m.measurement n.measurement Option.isSome v = fail₂ v m n := by
  rw [Enlarge.fail,stopped,stopped]; rfl

#print axioms charge_opposite
#print axioms mass_price
#print axioms actual_fail
end Grove
end MIPStar.GapFormal.ScalePrice
