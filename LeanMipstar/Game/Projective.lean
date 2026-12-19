import LeanMipstar.Game.Defs

/-!
# Projective measurements suffice (Naimark dilation)

Every finite-dimensional tensor-product strategy can be dilated to a projective one with the same
correlation, so the entangled value `Game.qValue` (defined with POVMs) is also the supremum over
projective strategies (Definitions 5.2–5.3 of arXiv:2001.04383).

What is preserved: `POVM.exists_dilation` gives one isometry common to the whole family of POVMs;
`QStrategy.exists_projective` preserves the entire correlation (in larger, unspecified
dimensions); and `Game.qValue_eq_sSup_projective` is an equality of suprema, so it says nothing
about attaining the value in a fixed dimension.

For one player with POVMs `E^x` on `ℂ^ι`, write `E^x_a = (B^x_a)ᴴ B^x_a` and let `W_x` be the
isometry `u ↦ (B^x_a u)_a` into `ℂ^(A × ι)`. On `ℂ^ι ⊕ ℂ^(A × ι)` the matrix
`U_x = [[0, W_xᴴ], [W_x, 1 - W_x W_xᴴ]]` is a Hermitian unitary, and
`P^x_a = U_x D_a U_x`, with `D_a` the diagonal projection onto `e_{a₀}`-padding (for `a = a₀`)
plus the `a`-th block, is a projective measurement compressing to `E^x_a` under the inclusion
`J = [1; 0]`.
-/

open scoped Kronecker ComplexOrder
open Matrix

namespace MIPStar

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

namespace Naimark

lemma sum_diagonal {κ : Type*} [DecidableEq κ] (f : A → κ → ℂ) :
    ∑ a, diagonal (f a) = diagonal (∑ a, f a) := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [diagonal_apply_ne _ h]

variable {ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq A]

/-- The diagonal projection used in the dilation, on `ℂ^ι ⊕ ℂ^(Fin n × ι)`. -/
noncomputable def diag (a₀ a : A) : Matrix (ι ⊕ (Fin (Fintype.card A) × ι))
    (ι ⊕ (Fin (Fintype.card A) × ι)) ℂ :=
  diagonal (Sum.elim (fun _ => if a = a₀ then 1 else 0)
    (fun p => if (Fintype.equivFin A).symm p.1 = a then 1 else 0))

lemma diag_mul_self (a₀ a : A) : diag (ι := ι) a₀ a * diag a₀ a = diag a₀ a := by
  classical
  unfold diag
  rw [diagonal_mul_diagonal]
  congr 1
  funext k
  rcases k with i | p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp

lemma diag_conjTranspose (a₀ a : A) : (diag (ι := ι) a₀ a)ᴴ = diag a₀ a := by
  classical
  unfold diag
  rw [diagonal_conjTranspose]
  congr 1
  funext k
  rcases k with i | p <;> simp only [Pi.star_apply, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp

lemma sum_diag (a₀ : A) : ∑ a, diag (ι := ι) a₀ a = 1 := by
  unfold diag
  rw [← diagonal_one, sum_diagonal]
  congr 1
  funext k
  rcases k with i | p
  · simp [Finset.sum_apply]
  · simp [Finset.sum_apply]

/-- Single-player dilation with a chosen base answer. -/
theorem exists_dilation_of (a₀ : A) (E : X → POVM A ι) :
    ∃ (J : Matrix (ι ⊕ (Fin (Fintype.card A) × ι)) ι ℂ)
      (P : X → POVM A (ι ⊕ (Fin (Fintype.card A) × ι))),
      Jᴴ * J = 1 ∧ (∀ x, (P x).IsProjective) ∧ ∀ x a, Jᴴ * (P x).E a * J = (E x).E a := by
  classical
  set e := Fintype.equivFin A
  have hB : ∀ x a, ∃ M : Matrix ι ι ℂ, (E x).E a = Mᴴ * M := fun x a =>
    posSemidef_iff_eq_conjTranspose_mul_self.mp ((E x).posSemidef a)
  choose Bm hBm using hB
  let W : X → Matrix (Fin (Fintype.card A) × ι) ι ℂ := fun x =>
    Matrix.of fun p j => Bm x (e.symm p.1) p.2 j
  let Q : A → Matrix (Fin (Fintype.card A) × ι) (Fin (Fintype.card A) × ι) ℂ := fun a =>
    diagonal fun p => if e.symm p.1 = a then 1 else 0
  have hWQW : ∀ x a, (W x)ᴴ * Q a * W x = (E x).E a := by
    intro x a
    rw [hBm x a]
    rw [Matrix.mul_assoc]
    ext j k
    simp only [W, Q, mul_apply, conjTranspose_apply, of_apply, diagonal_apply,
      Fintype.sum_prod_type, Equiv.symm_apply_eq, Prod.mk.injEq]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have hWW : ∀ x, (W x)ᴴ * W x = 1 := by
    intro x
    have h1 : ∑ a, Q a = 1 := by
      rw [← diagonal_one, sum_diagonal]
      congr 1; funext p; simp [Finset.sum_apply]
    calc (W x)ᴴ * W x = (W x)ᴴ * (∑ a, Q a) * W x := by simp [h1]
      _ = ∑ a, (W x)ᴴ * Q a * W x := by rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = 1 := by simp_rw [hWQW]; exact (E x).sum_eq_one
  let U : X → Matrix (ι ⊕ (Fin (Fintype.card A) × ι)) (ι ⊕ (Fin (Fintype.card A) × ι)) ℂ :=
    fun x => fromBlocks 0 (W x)ᴴ (W x) (1 - W x * (W x)ᴴ)
  have hUh : ∀ x, (U x)ᴴ = U x := by
    intro x
    simp only [U, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose,
      conjTranspose_sub, conjTranspose_one, conjTranspose_mul]
  have hUU : ∀ x, U x * U x = 1 := by
    intro x
    simp only [U, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      hWW, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    have h3 : W x * (W x)ᴴ * (W x * (W x)ᴴ) = W x * (W x)ᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W x)ᴴ, hWW, Matrix.one_mul]
    have h4 : W x * (W x)ᴴ * W x = W x := by rw [Matrix.mul_assoc, hWW, Matrix.mul_one]
    rw [← Matrix.mul_assoc (W x)ᴴ, hWW, Matrix.one_mul, h3, h4, sub_self, sub_self]
    rw [← fromBlocks_one]
    congr 1
    abel
  let P : X → POVM A (ι ⊕ (Fin (Fintype.card A) × ι)) := fun x =>
    { E := fun a => U x * diag a₀ a * U x
      posSemidef := fun a => by
        have hD : (diag (ι := ι) a₀ a).PosSemidef := by
          have h : diag (ι := ι) a₀ a = (diag a₀ a)ᴴ * diag a₀ a := by
            rw [diag_conjTranspose, diag_mul_self]
          rw [h]
          exact posSemidef_conjTranspose_mul_self _
        have := hD.mul_mul_conjTranspose_same (U x)
        rwa [hUh] at this
      sum_eq_one := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_diag, Matrix.mul_one, hUU] }
  refine ⟨fromRows 1 0, P, ?_, ?_, ?_⟩
  · rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp
  · intro x a
    change U x * diag a₀ a * U x * (U x * diag a₀ a * U x) = U x * diag a₀ a * U x
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U x) (U x), hUU, Matrix.one_mul, ← Matrix.mul_assoc (diag a₀ a),
      diag_mul_self]
  · intro x a
    have hUJ : U x * fromRows 1 0 = fromRows 0 (W x) := by
      simp only [U, fromBlocks_mul_fromRows]
      simp
    have hJU : (fromRows (1 : Matrix ι ι ℂ) 0)ᴴ * U x = fromCols 0 (W x)ᴴ := by
      rw [← hUh x, ← conjTranspose_mul, hUJ, conjTranspose_fromRows_eq_fromCols_conjTranspose]
      simp
    change (fromRows (1 : Matrix ι ι ℂ) 0)ᴴ * (U x * diag a₀ a * U x) * fromRows 1 0 = _
    have hD : diag (ι := ι) a₀ a = fromBlocks (diagonal fun _ => if a = a₀ then 1 else 0) 0 0
        (Q a) := by
      unfold diag
      rw [← fromBlocks_diagonal]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJU, Matrix.mul_assoc, hUJ, hD,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp [hWQW]

end Naimark

/-- Single-player Naimark dilation: a family of POVMs on `ℂ^ι` is the compression of a family
of projective measurements on a larger space by one isometry `J` (`Jᴴ * J = 1`), the same for
every member of the family. -/
theorem POVM.exists_dilation {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : X → POVM A ι) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (J : Matrix κ ι ℂ) (P : X → POVM A κ),
      Jᴴ * J = 1 ∧ (∀ x, (P x).IsProjective) ∧ ∀ x a, Jᴴ * (P x).E a * J = (E x).E a := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · exact ⟨ι, inferInstance, inferInstance, 1, isEmptyElim, by simp, isEmptyElim, isEmptyElim⟩
  · have hA : Nonempty A := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 := (E x).sum_eq_one
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
      obtain ⟨i⟩ := ‹Nonempty ι›
      have := congrFun (congrFun h1 i) i
      simp at this
    obtain ⟨a₀⟩ := hA
    obtain ⟨J, P, h1, h2, h3⟩ := Naimark.exists_dilation_of a₀ E
    exact ⟨_, inferInstance, inferInstance, J, P, h1, h2, h3⟩

/-- Naimark dilation for strategies: every strategy has a projective strategy, possibly in larger
dimensions, with exactly the same correlation. -/
theorem QStrategy.exists_projective {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (S : QStrategy X Y A B ιA ιB) :
    ∃ (κA κB : Type) (_ : Fintype κA) (_ : DecidableEq κA) (_ : Fintype κB) (_ : DecidableEq κB)
      (S' : QStrategy X Y A B κA κB), S'.IsProjective ∧ S'.corr = S.corr := by
  classical
  have hne : Nonempty (ιA × ιB) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := S.norm_ψ
    simp [dotProduct] at this
  haveI : Nonempty ιA := ⟨hne.some.1⟩
  haveI : Nonempty ιB := ⟨hne.some.2⟩
  obtain ⟨κA, _, _, JA, PA, hJA, hPA, hEA⟩ := POVM.exists_dilation S.alice
  obtain ⟨κB, _, _, JB, PB, hJB, hPB, hEB⟩ := POVM.exists_dilation S.bob
  have key : ∀ M : Matrix (κA × κB) (κA × κB) ℂ,
      star ((JA ⊗ₖ JB) *ᵥ S.ψ) ⬝ᵥ (M *ᵥ ((JA ⊗ₖ JB) *ᵥ S.ψ)) =
        star S.ψ ⬝ᵥ (((JA ⊗ₖ JB)ᴴ * M * (JA ⊗ₖ JB)) *ᵥ S.ψ) := by
    intro M
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  refine ⟨κA, κB, inferInstance, inferInstance, inferInstance, inferInstance,
    { ψ := (JA ⊗ₖ JB) *ᵥ S.ψ
      norm_ψ := by
        have := key 1
        rw [Matrix.mul_one, conjTranspose_kronecker, ← mul_kronecker_mul, hJA, hJB,
          one_kronecker_one, one_mulVec, one_mulVec] at this
        rw [this, S.norm_ψ]
      alice := PA
      bob := PB }, ⟨hPA, hPB⟩, ?_⟩
  funext x y a b
  simp only [QStrategy.corr]
  rw [key, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hEA, hEB]

/-- The entangled value is the supremum over projective strategies (an equality of suprema; the
dimensions of near-optimal strategies are not preserved). -/
theorem Game.qValue_eq_sSup_projective (G : Game X Y A B) :
    G.qValue = sSup {v | ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB)
      (_ : DecidableEq ιB) (S : QStrategy X Y A B ιA ιB), S.IsProjective ∧ G.winProb S.corr = v}
    := by
  unfold Game.qValue
  congr 1
  ext v
  constructor
  · rintro ⟨ιA, ιB, _, _, _, _, S, rfl⟩
    obtain ⟨κA, κB, i1, i2, i3, i4, S', hP, hc⟩ := S.exists_projective
    exact ⟨κA, κB, i1, i2, i3, i4, S', hP, by rw [hc]⟩
  · rintro ⟨ιA, ιB, i1, i2, i3, i4, S, -, rfl⟩
    exact ⟨ιA, ιB, i1, i2, i3, i4, S, rfl⟩

end MIPStar
