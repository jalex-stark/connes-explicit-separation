import Connes.Dinur.BridgeFourier.Incidence

/-! Matrix spaces are linear maps, without chosen bases. A column of a matrix
frequency is its restriction to a family of rank-one maps. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open Finset Module
open scoped Classical

variable {K V Y W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

/-- A column indexed by a linear functional on the input. -/
def column (f : Dual K V) (d : Dual K (V →ₗ[K] Y)) : Dual K Y :=
  d.comp (LinearMap.smulRightₗ f)

theorem nonzero_column [Finite V] {d : Dual K (V →ₗ[K] Y)} (hd : d ≠ 0) :
    ∃ f : Dual K V, column f d ≠ 0 := by
  by_contra! h
  apply hd
  let b := Module.finBasis K V
  apply LinearMap.ext
  intro H
  have he : ∑ i, (b.coord i).smulRight (H (b i)) = H := by
    ext x
    rw [LinearMap.sum_apply]
    simp_rw [LinearMap.smulRight_apply, ← map_smul, ← map_sum, b.coord_apply, b.sum_repr]
  change d H = 0
  rw [← he, map_sum]
  exact Finset.sum_eq_zero fun i _ => LinearMap.congr_fun (h (b.coord i)) (H (b i))

/-- Substitution H ↦ T ∘ H on unrestricted exposure matrices. -/
def post (V : Type) [AddCommGroup V] [Module K V] (T : Onto K Y W) :
    (V →ₗ[K] Y) →ₗ[K] (V →ₗ[K] W) := LinearMap.compRight K T.val

theorem post_onto (V : Type) [AddCommGroup V] [Module K V] (T : Onto K Y W) :
    Function.Surjective (post V T) := by
  obtain ⟨R,hR⟩ := T.val.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr T.property)
  intro A
  exact ⟨R.comp A, LinearMap.ext (fun x => LinearMap.congr_fun hR (A x))⟩

lemma column_post (T : Onto K Y W) (f : Dual K V) (d : Dual K (V →ₗ[K] W)) :
    column f ((post V T).dualMap d) = T.val.dualMap (column f d) := by
  ext y
  change d (T.val.comp (f.smulRight y)) = d (f.smulRight (T.val y))
  apply congrArg d
  ext x
  simp

section incidence
variable [CharP K 2]

def matrixProbe (V : Type) [AddCommGroup V] [Module K V]
    [Fintype (V →ₗ[K] W)] [Fintype (V →ₗ[K] Y)] [Fintype (Dual K (V →ₗ[K] W))]
    [Fintype (Dual K (V →ₗ[K] Y))] (T : Onto K Y W) :
    Probe (walsh K (V →ₗ[K] W)) (walsh K (V →ₗ[K] Y)) :=
  linearProbe (post V T) (post_onto V T)

/-- The incidence premise of the Fourier contraction follows for all matrix
frequencies. The chosen column can depend on the frequency, but never on T. -/
theorem matrix_incidence [Finite V] [Fintype Y] [Fintype W]
    [Fintype (V →ₗ[K] W)] [Fintype (V →ₗ[K] Y)] [Fintype (Dual K (V →ₗ[K] W))]
    [Fintype (Dual K (V →ₗ[K] Y))] [Fintype (Onto K Y W)] [Nonempty (Onto K Y W)] :
    Probe.Incidence (matrixProbe (K := K) (Y := Y) (W := W) V) (rate Y W) := by
  intro d hd
  obtain ⟨f,hf⟩ := nonzero_column hd
  refine le_trans ?_ (le_of_eq (Onto.incidence (W := W) hf))
  apply mean_mono
  intro T
  apply bit_mono
  rintro ⟨e, rfl⟩
  exact ⟨column f e, (column_post T f e).symm⟩

end incidence
#print axioms nonzero_column
#print axioms post_onto
#print axioms matrix_incidence
end MIPStar.Connes.Dinur.BridgeFourier
