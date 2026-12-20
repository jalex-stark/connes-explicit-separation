import Connes.GapFormal.MenuRule

/-! sec:packed. Regroup ordered prompt masses using integer weights. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tableau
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
open Panel (Face word)

/-- Sum the costs of one row using Bob's role multiplicities (sec:packed). -/
def columns (u : AKey → BKey → ℝ) (x : AKey) :=
  32*u x .one + 49*u x .two + 48*u x (.three ()) + 66*u x .ask + 28*u x .mirror +
  11*∑ i, u x (.ref i)

/-- Sum ordered prompt costs with both players' multiplicities (sec:packed). -/
def ordered (u : AKey → BKey → ℝ) :=
  ∑ x, ∑ y, (countA x:ℝ)*(countB y:ℝ)*u x y

/-- Collect the contribution of a fixed Alice role (sec:packed). -/
lemma pay_columns (u : AKey → BKey → ℝ) (x : AKey) :
    ∑ y, (countA x:ℝ)*(countB y:ℝ)*u x y = countA x * columns u x := by
  simp only [mul_assoc,← mul_sum]
  congr 1
  rw [sum_role]
  norm_num [Fintype.sum_unique,columns,countB,← mul_sum]

/-- Expand the outer role sum using Alice's multiplicities (sec:packed). -/
lemma pay_rows (u : AKey → BKey → ℝ) :
    ordered u = 4*(33*columns u .one + 43*columns u .two +
      74*(U Label).E (fun i => columns u (.three i)) + 54*columns u .ask +
      22*columns u .mirror + 10*∑ i, columns u (.ref i)) := by
  simp only [ordered,pay_columns]
  rw [sum_role]
  simp only [countA,Nat.cast_mul,Nat.cast_ofNat,Draw.E,Draw.uniform,Incidence.Label,
    Fintype.card_fin,← mul_sum,Nat.cast_one]
  ring

#print axioms pay_rows
end MIPStar.GapFormal.ScalePrice.Tableau
