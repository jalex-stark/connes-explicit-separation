import Connes.GapFormal.TileWords

/-! costfree.tex. Translating a Walsh sum on any finite register. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

open BridgeWalsh (ip ip_self ip_sym ip_sum_r ip_smul_l ip_smul_r)
open BridgeHybrid (group part)
local notation "N₂" => BridgeJoin.sq

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [DecidableEq V]
variable (P : Pairing F V)
omit [Fintype F] [DecidableEq V]

include F in
omit [Fintype V] in
/-- Each vector is its own additive inverse in the binary space (sec:freegame). -/
lemma involution (w : V) : w+w = 0 := by
  calc
    _ = ((1:F)+1) • w := by rw [add_smul,one_smul]
    _ = _ := by rw [CharTwo.add_self_eq_zero,zero_smul]

include F in
omit [Fintype V] in
/-- Adding the same vector twice fixes the initial value (sec:freegame). -/
lemma add_twice (w x : V) : x+w+w = x := by
  rw [add_assoc,involution (F:=F),add_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Translating the input multiplies the Walsh coefficient by the corresponding sign
(sec:freegame). -/
lemma translation (w x : V) (f : V → ι → ℂ) :
    walsh P (fun j => f (j+w)) x = sgn (P.twist.bit x w) • walsh P f x := by
  unfold walsh
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight w)]
  simp only [Equiv.coe_addRight,add_twice (F:=F),P.addL,sgn_xor,P.symmetric w x,
    Finset.smul_sum,smul_smul]
  exact sum_congr rfl fun i _ => by rw [mul_comm]

omit [DecidableEq ι] in
/-- Move a common matrix action outside the Walsh sum (sec:freegame). -/
lemma applied (f : V → ι → ℂ) (x : V) (T : Op ι) :
    walsh P (fun j => T *ᵥ f j) x = T *ᵥ walsh P f x := by
  simp only [walsh,mulVec_sum,mulVec_smul]

#print axioms translation
#print axioms applied
end MIPStar.GapFormal.ScalePrice.Tile
