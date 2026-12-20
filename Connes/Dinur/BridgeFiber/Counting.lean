import Connes.Dinur.BridgeFiber.Affine

/-! Elementary finite linear-map counting used by the rank restriction. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open Finset

/-- Local enumeration of linear maps. No global instance is installed. -/
def mapFintype (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype V] [Fintype W] :
    Fintype (V →ₗ[K] W) := by
  classical
  exact Fintype.ofInjective (fun A : V →ₗ[K] W => (A : V → W))
    (fun A B h => LinearMap.ext fun x => congrFun h x)

/-- A finite vector space and its dual have the same number of elements. -/
def vectorDualEquiv (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    V ≃ Module.Dual K V := by
  classical
  exact (Module.Basis.ofVectorSpace K V).toDualEquiv.toEquiv

def dualFintype (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Fintype V] :
    Fintype (Module.Dual K V) := Fintype.ofEquiv V (vectorDualEquiv K V)

variable {K V Y W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

def goodFintype (H : V →ₗ[K] Y) (W : Type) [AddCommGroup W] [Module K W]
    [Fintype (V →ₗ[K] W)] : Fintype (GoodMaps H W) := by
  classical
  exact Fintype.ofFinite _

section Fibers

variable [Fintype V] [DecidableEq Y]

theorem fiber_card_eq (H : V →ₗ[K] Y) (x : V) :
    (fiber H x).card = (univ.filter (fun i => H i = 0)).card := by
  apply card_equiv (Equiv.addRight (-x))
  intro i
  simp [← sub_eq_add_neg, sub_eq_zero]

theorem fiber_card_ker (H : V →ₗ[K] Y) (x : V) [Fintype H.ker] :
    (fiber H x).card = Fintype.card H.ker := by
  classical
  rw [fiber_card_eq, Fintype.card_subtype]
  congr 1
  apply filter_congr
  intro i _
  exact LinearMap.mem_ker.symm

/-- Uniform surjective linear maps of finite spaces have equal-sized fibers. -/
theorem card_linear_zero [Fintype Y] (H : V →ₗ[K] Y) (onto : Function.Surjective H) :
    Fintype.card V = Fintype.card Y * (univ.filter (fun i => H i = 0)).card := by
  calc
    _ = ∑ y, (univ.filter (fun i => H i = y)).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (f := H) fun _ _ => mem_univ _
    _ = ∑ _y : Y, (univ.filter (fun i => H i = 0)).card := by
      refine sum_congr rfl fun y _ => ?_
      obtain ⟨x, rfl⟩ := onto y
      exact fiber_card_eq H x
    _ = _ := by simp

/-- An exposure need not be onto. Every nonempty fiber has at least
#V / #Y elements, expressed without division. -/
theorem fiber_lower [Fintype Y] (H : V →ₗ[K] Y) (x : V) :
    Fintype.card V ≤ Fintype.card Y * (fiber H x).card := by
  calc
    _ = ∑ y, (univ.filter (fun i => H i = y)).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (f := H) fun _ _ => mem_univ _
    _ ≤ ∑ _y : Y, (fiber H x).card := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ Set.range H
      · obtain ⟨z, rfl⟩ := hy
        exact le_of_eq ((fiber_card_eq H z).trans (fiber_card_eq H x).symm)
      · have hz : ∀ z, H z ≠ y := fun z he => hy ⟨z, he⟩
        simp [hz]
    _ = _ := by simp

end Fibers

/-- Restrict the output of a nonzero functional to the kernel of H. -/
def scalarRestriction (H : V →ₗ[K] Y) (z : Module.Dual K W) :
    (V →ₗ[K] W) →ₗ[K] Module.Dual K H.ker where
  toFun A := z.comp (A.comp H.ker.subtype)
  map_add' A B := by ext x; simp
  map_smul' c A := by ext x; simp

/-- Every functional on the kernel can be realized, by extending it and
mapping along a target vector on which z takes value one. -/
theorem scalarRestriction_onto (H : V →ₗ[K] Y) {z : Module.Dual K W} (hz : z ≠ 0) :
    Function.Surjective (scalarRestriction H z) := by
  have ne : ∃ w, z w ≠ 0 := by
    by_contra! h
    exact hz (LinearMap.ext h)
  obtain ⟨w, hw⟩ := ne
  let v := (z w)⁻¹ • w
  have hv : z v = 1 := by simp [v, hw]
  intro ψ
  refine ⟨(Subspace.dualLift H.ker ψ).smulRight v, ?_⟩
  ext x
  change z (Subspace.dualLift H.ker ψ x • v) = ψ x
  simp [hv]

/-- Failure of surjectivity supplies a nonzero annihilating functional. -/
theorem missed_functional {H : V →ₗ[K] Y} {A : V →ₗ[K] W} (bad : ¬ Full H A) :
    ∃ z : Module.Dual K W, z ≠ 0 ∧ scalarRestriction H z A = 0 := by
  let f := A.comp H.ker.subtype
  have hn : ¬ Function.Surjective f := by
    intro hs
    apply bad
    intro w
    obtain ⟨x, hx⟩ := hs w
    exact ⟨x, x.property, hx⟩
  rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨z, hzero, hne⟩ := hn
  exact ⟨z, hne, hzero⟩

#print axioms fiber_lower
#print axioms scalarRestriction_onto
#print axioms missed_functional

end MIPStar.Connes.Dinur.BridgeFiber
