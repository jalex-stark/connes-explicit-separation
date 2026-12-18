module

public import Connes.CrownExact
public import Connes.CrownWalks
public import Mathlib.GroupTheory.Subgroup.Centralizer

@[expose] public section
/-! SQUARES §2. Work in the centralizer of the lamp sign to get a group
in which the sign is central on every element, including unused labels. -/
namespace MIPStar.Connes.Crown

open ConnesSeven ConnesCrown
noncomputable section
variable {G : Type} [Group G]

private theorem inherit_four (S : Subgroup G) (x r t y : S)
    (h : Four x.val r.val t.val y.val) : Four x r t y := by
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,_⟩,_,_,_⟩,z⟩ := h
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  all_goals first | exact Subtype.ext z.eq | apply Subtype.ext; assumption

/-- A genuine group model of the signed finite program. -/
structure Solution (G : Type) [Group G] where
  j : G
  X : Fin 27 → G
  nontrivial : j ≠ 1
  involution : j*j = 1
  central : ∀ x : G, j*x = x*j
  walks : ∀ i, read X (words i) = target j i

/-- The sign of the two translated lamps in the concrete permutation group. -/
theorem solution : ∃ (G : Type) (_ : Group G), Nonempty (Solution G) := by
  let S := Subgroup.centralizer ({J} : Set Ambient)
  let j : S := ⟨J,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let x : S := ⟨embed a0,Subgroup.mem_centralizer_singleton_iff.mpr model.centralA.eq⟩
  let r : S := ⟨embed r0,Subgroup.mem_centralizer_singleton_iff.mpr model.centralR.eq⟩
  let t : S := ⟨embed t0,Subgroup.mem_centralizer_singleton_iff.mpr model.centralT.eq⟩
  let y : S := ⟨rider,Subgroup.mem_centralizer_singleton_iff.mpr model.centralY.eq⟩
  have h := inherit_four S x r t y model.laws
  have k : ad (ad r (ad y (ad y x))) (ad t (y^3)) * ad t (y^3) =
      j * (ad t (y^3) * ad (ad r (ad y (ad y x))) (ad t (y^3))) := by
    apply Subtype.ext
    have e : ad rider (ad rider (embed a0)) = embed c0 := by rw [ride_a,ride_b]
    have m := odd_pair
    rw [← e] at m
    exact m
  obtain ⟨X,m⟩ := exact_rows h k
  refine ⟨S,inferInstance,⟨j,X,?_,Subtype.ext model.involution,?_,m.walks⟩⟩
  · exact fun e => model.nontrivial (congrArg Subtype.val e)
  · intro v
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp v.prop).symm

#print axioms solution

end
end MIPStar.Connes.Crown
