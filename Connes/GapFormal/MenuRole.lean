import Connes.GapFormal.PanelMass

/-! sec:packed. A square prompt or an additional prompt on either side. -/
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

/-- Square, joint, mirror and reference roles with labels on the third role (sec:packed). -/
inductive Role (L : Type) where
  | one
  | two
  | three (l : L)
  | ask
  | mirror
  | ref (i : Fin 3)
  deriving Fintype, DecidableEq

/-- The first square role witnesses nonemptiness (sec:packed). -/
instance {L : Type} : Nonempty (Role L) := ⟨.one⟩

variable {L : Type} [Fintype L]

/-- Enumerate the roles by four singletons, third labels and reference indices (sec:packed). -/
def names : Role L ≃ Option (Option (Option (Option (L ⊕ Fin 3)))) where
  toFun
    | .one => none
    | .two => some none
    | .ask => some (some none)
    | .mirror => some (some (some none))
    | .three l => some (some (some (some (.inl l))))
    | .ref i => some (some (some (some (.inr i))))
  invFun
    | none => .one
    | some none => .two
    | some (some none) => .ask
    | some (some (some none)) => .mirror
    | some (some (some (some (.inl l)))) => .three l
    | some (some (some (some (.inr i)))) => .ref i
  left_inv := by rintro (_|_|_|_|_|_ ) <;> rfl
  right_inv := by rintro (_|(_|(_|(_|(_|_))))) <;> rfl

/-- Expand a sum over the role type by constructors (sec:packed). -/
lemma sum_role {E : Type} [AddCommMonoid E] (f : Role L → E) :
    (∑ x, f x) = f .one + f .two + (∑ i, f (.three i)) + f .ask + f .mirror +
      (∑ i, f (.ref i)) := by
  rw [← Equiv.sum_comp names.symm f]
  simp only [Fintype.sum_option,Fintype.sum_sum_type,names,Equiv.coe_fn_symm_mk]
  simp only [add_assoc]
  rw [add_left_comm (f .mirror),add_left_comm (f .ask)]

/-- Alice's roles with all third-row labels (sec:packed). -/
abbrev AKey := Role Label
/-- Bob's roles with one third-column label (sec:packed). -/
abbrev BKey := Role Unit

/-- Number of visible aliases assigned to each Alice role (sec:packed). -/
def countA : AKey → ℕ
  | .one => 33*4
  | .two => 43*4
  | .three _ => 1
  | .ask => 54*4
  | .mirror => 22*4
  | .ref _ => 10*4

/-- Number of visible aliases assigned to each Bob role (sec:packed). -/
def countB : BKey → ℕ
  | .one => 32
  | .two => 49
  | .three _ => 48
  | .ask => 66
  | .mirror => 28
  | .ref _ => 11

/-- Alice's full question including its alias (sec:packed). -/
abbrev Alice := Σ x, Fin (countA x)
/-- Bob's full question including its alias (sec:packed). -/
abbrev Bob := Σ y, Fin (countB y)

/-- Alice has exactly 1024 questions (sec:packed). -/
lemma sizeA : Fintype.card Alice = 1024 := by
  rw [Fintype.card_sigma,sum_role]
  simp [countA,Incidence.Label]

/-- Bob has exactly 256 questions (sec:packed). -/
lemma sizeB : Fintype.card Bob = 256 := by
  rw [Fintype.card_sigma,sum_role]
  simp [countB]

#print axioms sum_role
#print axioms sizeA
#print axioms sizeB
end MIPStar.GapFormal.ScalePrice.Tableau
