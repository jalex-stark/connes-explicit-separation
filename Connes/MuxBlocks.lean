module

public import Connes.Dilate.Statement

@[expose] public section
/-! MUX §1, generalized from Dilate. Single-space ingredients for the Naimark construction.
The block involution and its isometry are adapted from the proof in
LeanMipstar/Game/Projective.lean. We use arbitrary finite answers,
and we retain the orthogonality equations between distinct projections. -/
namespace MIPStar.Connes.Mux

open Matrix
noncomputable section

/-- Finite projective measurement before changing coordinates to Fin. -/
structure Family {α : Type} [Fintype α] {ι : Type} [Fintype ι] [DecidableEq ι] (P : α → Matrix ι ι ℂ) :
    Prop where
  adj : ∀ a, (P a)ᴴ = P a
  idem : ∀ a, P a * P a = P a
  orth : ∀ a b, a ≠ b → P a * P b = 0
  total : ∑ a, P a = 1

variable {α ι κ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Projection onto coordinates carrying a specified answer. -/
def coord (f : ι → α) (a : α) : Matrix ι ι ℂ :=
  diagonal fun i => if f i = a then 1 else 0

theorem coord_family (f : ι → α) : Family (coord f) := by
  constructor
  · intro a
    rw [coord,diagonal_conjTranspose]
    congr 1
    funext i
    simp only [Pi.star_apply]
    split <;> simp
  · intro a
    rw [coord,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  · intro a b h
    rw [coord,coord,diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq,Matrix.zero_apply]
      by_cases he : f i = a
      · rw [ite_eq_left he,ite_eq_right (he ▸ h),mul_zero]
      · rw [ite_eq_right he,zero_mul]
    · rw [diagonal_apply_ne _ hij,Matrix.zero_apply]
  · ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst j
      simp [coord]
    · simp [coord,h]

/-- Conjugation by a Hermitian involution preserves a partition. -/
theorem Family.conj {P : α → Matrix ι ι ℂ} (h : Family P) (U : Matrix ι ι ℂ)
    (ha : Uᴴ = U) (hu : U * U = 1) : Family (fun a => U * P a * U) := by
  have he (a b) : U * P a * U * (U * P b * U) = U * (P a * P b) * U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U U,hu,Matrix.one_mul]
  constructor
  · intro a
    rw [conjTranspose_mul,conjTranspose_mul,ha,h.adj,Matrix.mul_assoc]
  · intro a
    rw [he,h.idem]
  · intro a b hne
    rw [he,h.orth a b hne,Matrix.mul_zero,Matrix.zero_mul]
  · rw [← Finset.sum_mul,← Finset.mul_sum,h.total,Matrix.mul_one,hu]

/-- Extend the isometry in the lower-left corner to a Hermitian involution. -/
def rotation (W : Matrix κ ι ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  fromBlocks 0 Wᴴ W (1 - W * Wᴴ)

omit [DecidableEq ι] [Fintype κ] in
theorem rotation_adj (W : Matrix κ ι ℂ) : (rotation W)ᴴ = rotation W := by
  simp only [rotation,fromBlocks_conjTranspose,conjTranspose_zero,
    conjTranspose_conjTranspose,conjTranspose_sub,conjTranspose_one,conjTranspose_mul]

theorem rotation_sq {W : Matrix κ ι ℂ} (hW : Wᴴ * W = 1) : rotation W * rotation W = 1 := by
  simp only [rotation,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,
    hW,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
  have hp : W * Wᴴ * W = W := by rw [Matrix.mul_assoc,hW,Matrix.mul_one]
  rw [← Matrix.mul_assoc Wᴴ,hW,Matrix.one_mul,← Matrix.mul_assoc _ W Wᴴ,hp,sub_self,
    sub_self,← fromBlocks_one]
  congr 1
  abel

/-- The upper inclusion is the same for all questions. -/
def includeTop (ι κ : Type) [DecidableEq ι] : Matrix (ι ⊕ κ) ι ℂ :=
  fromRows 1 0

omit [DecidableEq κ] in
theorem includeTop_iso : (includeTop ι κ)ᴴ * includeTop ι κ = 1 := by
  rw [includeTop,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
  simp

theorem compress_rotation (W : Matrix κ ι ℂ) (f : ι → α) (g : κ → α) (a : α) :
    (includeTop ι κ)ᴴ * (rotation W * coord (Sum.elim f g) a * rotation W) * includeTop ι κ =
      Wᴴ * coord g a * W := by
  have hUJ : rotation W * includeTop ι κ = fromRows 0 W := by
    simp [rotation, includeTop,fromBlocks_mul_fromRows]
  have hJU : (includeTop ι κ)ᴴ * rotation W = fromCols 0 Wᴴ := by
    rw [← rotation_adj W, ← conjTranspose_mul, hUJ,
      conjTranspose_fromRows_eq_fromCols_conjTranspose,conjTranspose_zero]
  have hD : coord (Sum.elim f g) a = fromBlocks (coord f a) 0 0 (coord g a) := by
    rw [coord,coord,coord,fromBlocks_diagonal]
    congr 1
    funext i
    cases i <;> rfl
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hJU,Matrix.mul_assoc,hUJ,hD,
    fromCols_mul_fromBlocks,fromCols_mul_fromRows]
  simp

#print axioms coord_family
#print axioms rotation_sq
#print axioms compress_rotation

end
end MIPStar.Connes.Mux
