import Connes.GapFormal.SubfieldSize

/-! Dinur/paper/costreuse.tex. Retain seven coordinates on the
subfield in a binary basis. Fresh uniform masks remain uniform. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Hash
open Signal Wire Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [CharP F 2]

variable [Fintype F] (q : Fintype.card F = 2^18)

/-- Binary vectors of length seven (sec:reuse). -/
abbrev Bits := Fin 7 → ZMod 2

/-- A seven-bit vector has 128 possible values (sec:reuse). -/
lemma bits : Fintype.card Bits = 128 := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide

/-- Identify the binary vector alphabet with the transmitted seven-bit symbols (sec:reuse). -/
def rename : Bits ≃ Seven :=
  Fintype.equivOfCardEq (by rw [bits,Fintype.card_fin])

include q in
/-- Choose a surjective additive map from the subfield to seven bits (sec:reuse). -/
theorem projection : ∃ f : K F →+ Bits, Function.Surjective f := by
  letI := ZMod.algebra (K F) 2
  let b := Module.finBasis (ZMod 2) (K F)
  have m := Fintype.card_congr b.equivFun.toEquiv
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,subcard q] at m
  let n := Module.finrank (ZMod 2) (K F)
  have e : n = 9 := Nat.pow_right_injective (by decide : 2 ≤ 2) m.symm
  let i : Fin 7 ↪ Fin n := Fin.castLEEmb (by omega)
  refine ⟨⟨⟨fun x j => b.equivFun x (i j),?_⟩,?_⟩,?_⟩
  · funext j; simp
  · intro x y; funext j; simp
  · intro x
    let a : Fin n → ZMod 2 := Function.extend i x 0
    exact ⟨b.equivFun.symm a,funext fun j => by
      change b.equivFun (b.equivFun.symm a) (i j) = x j
      rw [LinearEquiv.apply_symm_apply]
      exact i.injective.extend_apply _ _ j⟩

/-- Collision probability for one distinct pair of field elements (sec:reuse). -/
def chi : ℝ := 1/128

/-- A uniform binary vector hits a prescribed value with probability one in 128 (sec:reuse). -/
lemma coin (a : Bits) :
    (Draw.uniform Bits).E (fun x => if x = a then 1 else 0) = chi := by
  simp only [Draw.E,Draw.uniform,bits,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    if_true,Nat.cast_ofNat,chi,one_div]

/-- The additive projection carries a uniform subfield element to a uniform binary vector
(sec:reuse). -/
lemma uniform (f : K F →+ Bits) (hf : Function.Surjective f)
    (v : Bits → ℝ) :
    (Draw.uniform (K F)).E (fun x => v (f x)) = (Draw.uniform Bits).E v :=
  Lists.push f (map_add f) hf v

#print axioms projection
#print axioms coin
#print axioms uniform
end MIPStar.GapFormal.ScalePrice.Hash
