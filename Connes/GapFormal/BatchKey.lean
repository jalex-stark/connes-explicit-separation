import Connes.GapFormal.HashMasks

/-! Dinur/paper/costreuse.tex. The concrete 38-bit key implements
the two hash laws for the hidden slot and for a pair of distinct slots. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Hash
open Signal Wire Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [CharP F 2]

variable [Fintype F] (q : Fintype.card F = 2^18)
variable (π : K F →+ Bits) (hπ : Function.Surjective π)

/-- The 38-bit batch key realizes both required sampling estimates (sec:reuse). -/
theorem fits (d : Prism.Design F) (s : Fin 12 ↪ F) :
    (masks q π hπ).Fits (bundle q π d s) := by
  constructor
  · intro f
    simp only [bundle,Draw.product_E,Masks.random,masks,Draw.bind_E,Draw.map_E]
    rw [Draw.flip]
    exact Draw.cong _ fun a => d.single (fun x => f (compress q π x (nine q a)))
  · intro f hf
    simp only [bundle,Draw.product_E,Masks.coupled,masks,Draw.bind_E,Draw.map_E]
    rw [d.p.flip,← Draw.scale]
    refine Draw.mono _ fun a => ?_
    let g := fun x y => f (compress q π x (nine q a)) (compress q π y (nine q a))
    exact d.dominate (f:=g) fun _ _ => hf _ _

include q in
/-- Choose a rational batch sampler and readout laws meeting the slot conditions (sec:reuse). -/
theorem exists_bundle :
    ∃ (b : Codes.Bundle F) (m : Masks F), m.Fits b := by
  obtain ⟨d⟩ := Prism.design q
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 12) ≤ Fintype.card F by rw [q,Fintype.card_fin]; decide)
  obtain ⟨f,h⟩ := projection q
  exact ⟨_,_,fits q f h d s⟩

#print axioms fits
#print axioms exists_bundle
end MIPStar.GapFormal.ScalePrice.Hash
