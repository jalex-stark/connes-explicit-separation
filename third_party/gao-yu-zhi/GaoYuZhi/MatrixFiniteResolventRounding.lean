/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixFiniteResolventRounding.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import GaoYuZhi.MatrixResolventFamilies

/-!
# Finite-family extension for resolvent sums
-/

@[expose] public section
namespace MIPStar.Connes.AltPort

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d n h : Nat}

noncomputable def matrixExtendFiniteFamily (F : Fin n → CMatrix d) (i : Nat) : CMatrix d :=
  if hi : i < n then F ⟨i, hi⟩ else 0

@[simp] theorem matrixExtendFiniteFamily_apply (F : Fin n → CMatrix d) (i : Fin n) :
    matrixExtendFiniteFamily F i = F i := by simp [matrixExtendFiniteFamily, i.isLt]

theorem matrixExtendFiniteFamily_projection (F : Fin n → CMatrix d) (hF : ∀ i, IsStarProjection (F i)) (i : Nat) :
    IsStarProjection (matrixExtendFiniteFamily F i) := by
  unfold matrixExtendFiniteFamily
  split_ifs
  · exact hF _
  · exact IsStarProjection.zero (CMatrix d)

theorem matrixExtendFiniteFamily_sum {α : Type*} [AddCommMonoid α]
    (F : Fin n → CMatrix d) (f : CMatrix d → α) :
    (∑ i ∈ Finset.range n, f (matrixExtendFiniteFamily F i)) = ∑ i, f (F i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (matrixExtendFiniteFamily F i))]
  simp only [matrixExtendFiniteFamily_apply]

theorem matrixExtendFiniteFamily_total (P : CMatrix d) (F : Fin n → CMatrix d) :
    matrixProjectionPartialSum P (matrixExtendFiniteFamily F) n = P + ∑ i, F i := by
  rw [matrixProjectionPartialSum]
  congr 1
  simpa only [id_eq] using matrixExtendFiniteFamily_sum F id

end MIPStar.Connes.AltPort
