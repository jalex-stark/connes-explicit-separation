import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
Every two ordered pairs of distinct points of a fixed affine fiber are
related by an affine automorphism preserving the exposure map. The linear
part is an explicit rank-one perturbation of the identity.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber

variable {K V Y W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

private theorem separating_form {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : V →ₗ[K] K, f x = 1 ∧ f y ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hy
  by_cases a : f y = 0
  · by_cases b : g x = 0
    · exact ⟨f + g, by simp [hf, b], by simp [a, hg]⟩
    · exact ⟨(g x)⁻¹ • g, by simp [b], by simp [hg, b]⟩
  · exact ⟨f, hf, a⟩

/-- The linear motion fixes the image under H and carries x to y. -/
theorem linear_motion [Finite V] (H : V →ₗ[K] Y) {x y : V}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : H x = H y) :
    ∃ e : V ≃ₗ[K] V, (∀ z, H (e z) = H z) ∧ e x = y := by
  obtain ⟨f, hf, hfy⟩ := separating_form (K := K) hx hy
  let u : V →ₗ[K] V := LinearMap.id + f.smulRight (y - x)
  have hu (z : V) : u z = z + f z • (y - x) := rfl
  have eu (z : V) : f (u z) = f z * f y := by
    rw [hu, map_add, map_smul, map_sub, hf, smul_eq_mul]
    ring
  have inj : Function.Injective u := by
    intro a b hab
    have hf' := congrArg f hab
    rw [eu, eu] at hf'
    rw [hu, hu, mul_right_cancel₀ hfy hf'] at hab
    exact add_right_cancel hab
  refine ⟨LinearEquiv.ofBijective u inj.bijective_of_finite, ?_, ?_⟩
  · intro z
    change H (u z) = H z
    simp [hu, h]
  · change u x = y
    rw [hu, hf, one_smul]
    abel

theorem affine_motion [Finite V] (H : V →ₗ[K] Y) {i j k l : V}
    (hij : i ≠ j) (hkl : k ≠ l) (hi : H i = H j) (hk : H k = H l) (hik : H i = H k) :
    ∃ e : V ≃ₗ[K] V, (∀ z, H (e z) = H z) ∧
      ∃ u : V, H u = 0 ∧ e i + u = k ∧ e j + u = l := by
  obtain ⟨e, he, hd⟩ := linear_motion H (sub_ne_zero.mpr hij.symm)
    (sub_ne_zero.mpr hkl.symm) (by simp [hi, hk])
  refine ⟨e, he, k - e i, by simp [he, hik], by abel, ?_⟩
  rw [map_sub] at hd
  calc
    _ = k + (e j - e i) := by abel
    _ = _ := by rw [hd]; abel

/-- Full rank on the kernel of H, with no rank assumption on H. -/
def Full (H : V →ₗ[K] Y) (A : V →ₗ[K] W) : Prop :=
  ∀ w, ∃ x, H x = 0 ∧ A x = w

abbrev GoodMaps (H : V →ₗ[K] Y) (W : Type) [AddCommGroup W] [Module K W] :=
  {A : V →ₗ[K] W // Full H A}

abbrev Coins (H : V →ₗ[K] Y) (W : Type) [AddCommGroup W] [Module K W] :=
  GoodMaps H W × W

def output {H : V →ₗ[K] Y} (o : Coins H W) (x : V) : W := o.1.val x + o.2

/-- Pull back maps by a linear motion, and adjust the shift to cancel the
translation. This permutes all full-rank maps times all output shifts. -/
theorem reindex_coins (H : V →ₗ[K] Y) (W : Type) [AddCommGroup W] [Module K W]
    [Finite (Coins H W)] (e : V ≃ₗ[K] V) (he : ∀ z, H (e z) = H z) (u : V) :
    ∃ σ : Equiv.Perm (Coins H W), ∀ o x, output (σ o) (e x + u) = output o x := by
  let pre (A : GoodMaps H W) : GoodMaps H W :=
    ⟨A.val.comp e.symm.toLinearMap, by
      intro w
      obtain ⟨x, hx, hw⟩ := A.property w
      exact ⟨e x, (he x).trans hx, by simp [hw]⟩⟩
  let move (o : Coins H W) : Coins H W := (pre o.1, o.2 - (pre o.1).val u)
  have eval (o : Coins H W) (x : V) : output (move o) (e x + u) = output o x := by
    simp [move, output, pre]
  have inj : Function.Injective move := by
    intro a b hab
    have hm (x : V) : output a x = output b x := by rw [← eval a x, hab, eval]
    have hs : a.2 = b.2 := by simpa [output] using hm 0
    refine Prod.ext (Subtype.ext ?_) hs
    ext x
    have hh := hm x
    rw [output, output, hs] at hh
    exact add_right_cancel hh
  exact ⟨Equiv.ofBijective move inj.bijective_of_finite, eval⟩

#print axioms affine_motion
#print axioms reindex_coins

end MIPStar.Connes.Dinur.BridgeFiber
