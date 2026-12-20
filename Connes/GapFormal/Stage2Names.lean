import Connes.GapFormal.CastLower

/-! sec:packed. Naming the 10-bit and 8-bit letters. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Second
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin Finset
open Signal (Draw)
open Incidence (Pairing Plane Design Label)
open Sampler (Plan)
open Tableau (Role Alice Bob AKey BKey countA countB)
open StagePlay (face Answer)
open Power (Address Site Projection Letters)
open scoped Classical Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

/-- Eight-bit word over the binary field (sec:packed). -/
abbrev Byte := Fin 8 → ZMod 2

/-- There are 256 eight-bit words (sec:packed). -/
lemma byte_size : Fintype.card Byte = 2^8 := by rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

/-- Field size and uniform projections onto both question alphabets (sec:packed). -/
structure Names (K : Type) [Field K] [Fintype K] where
  size : Fintype.card K = 1024
  a : Projection K K Alice
  b : Projection K Byte Bob

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Select the eight retained coordinates from the ten-bit basis (sec:packed). -/
def eight : Fin 8 ↪ Fin 10 := Fin.castLEEmb (by decide)

/-- Construct both letter projections using the binary basis (sec:packed). -/
def names [Algebra (ZMod 2) K] (h : Fintype.card K = 1024) : Names K := by
  have e : Module.finrank (ZMod 2) K = 10 := by
    have a := Fintype.card_congr (Module.finBasis (ZMod 2) K).equivFun.toEquiv
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,h] at a
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) a.symm
  let v := Module.finBasisOfFinrankEq (ZMod 2) K e
  let a := Fintype.equivOfCardEq (h.trans Tableau.sizeA.symm)
  let b := Fintype.equivOfCardEq (show Fintype.card Byte = Fintype.card Bob from
    byte_size.trans Tableau.sizeB.symm)
  let t : K →+ Byte := {
    toFun x := fun i => v.equivFun x (eight i)
    map_zero' := by funext i; simp
    map_add' := by intros; simp [funext_iff] }
  have hs : Function.Surjective t := by
    intro x
    refine ⟨v.equivFun.symm (Function.extend eight x 0),?_⟩
    funext i
    change v.equivFun _ _ = _
    rw [LinearEquiv.apply_symm_apply]
    exact eight.injective.extend_apply _ _ i
  exact ⟨h,⟨AddMonoidHom.id _,Function.surjective_id,a,Wire.uniform_equiv a⟩,
    ⟨t,hs,b,Wire.uniform_equiv b⟩⟩

/-- Choose a field and both projections for the second quadratic step (sec:packed). -/
theorem available : ∃ (K : Type) (_ : Field K) (_ : Fintype K), Nonempty (Names K) := by
  letI : Fintype (GaloisField 2 10) := Fintype.ofFinite _
  refine ⟨GaloisField 2 10,inferInstance,inferInstance,⟨names ?_⟩⟩
  rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]
  norm_num

#print axioms names
#print axioms available
end MIPStar.GapFormal.ScalePrice.Second
