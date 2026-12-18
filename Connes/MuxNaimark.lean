module

public import Connes.MuxBlocks

@[expose] public section
/-! MUX §1, generalized from Dilate. Adapted to the concrete
finite-answer format from the single-player proof in LeanMipstar/Game/Projective.lean.
All questions have the same inclusion into a common enlargement. -/
namespace MIPStar.Connes.Mux

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A single copy for the original space and one per outcome. -/
abbrev Amp (α ι : Type) := ι ⊕ (α × ι)

/-- The common state inclusion for every question to this player. -/
def J (α ι : Type) [DecidableEq ι] : Matrix (Amp α ι) ι ℂ := includeTop ι (α × ι)

variable {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]

theorem J_iso : (J α ι)ᴴ * J α ι = 1 := includeTop_iso

/-- Stack the Gram factors into a single isometry. -/
theorem stack (E : POVM α ι) :
    ∃ W : Matrix (α × ι) ι ℂ,
      Wᴴ * W = 1 ∧ ∀ a, Wᴴ * coord (Prod.fst : α × ι → α) a * W = E.E a := by
  have hR0 (a) : ∃ R : Matrix ι ι ℂ, E.E a = Rᴴ * R :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (E.posSemidef a).nonneg
  choose R hR using hR0
  let W : Matrix (α × ι) ι ℂ := Matrix.of fun p j => R p.1 p.2 j
  have h (a : α) : Wᴴ * coord (Prod.fst : α × ι → α) a * W = E.E a := by
    rw [hR a,Matrix.mul_assoc]
    ext i j
    simp only [W,coord,Matrix.mul_apply,conjTranspose_apply,of_apply,diagonal_apply,
      Fintype.sum_prod_type,Prod.mk.injEq]
    simp [ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
  refine ⟨W,?_,h⟩
  have hs : ∑ a, coord (Prod.fst : α × ι → α) a = 1 := (coord_family _).total
  calc
    Wᴴ * W = Wᴴ * (∑ a, coord (Prod.fst : α × ι → α) a) * W := by
      rw [hs,Matrix.mul_one]
    _ = ∑ a, Wᴴ * coord (Prod.fst : α × ι → α) a * W := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
    _ = 1 := by simp only [h,E.sum_eq_one]

/-- The projective family compresses to every effect of the initial POVM. -/
theorem dilate (E : POVM α ι) :
    ∃ P : α → Matrix (Amp α ι) (Amp α ι) ℂ,
      Family P ∧ ∀ a, (J α ι)ᴴ * P a * J α ι = E.E a := by
  obtain ⟨W,hW,h⟩ := stack E
  let f : Amp α ι → α := Sum.elim (fun _ => default) Prod.fst
  refine ⟨_, (coord_family f).conj (rotation W) (rotation_adj W) (rotation_sq hW), ?_⟩
  intro a
  exact (compress_rotation W (fun _ => default) Prod.fst a).trans (h a)

#print axioms J_iso
#print axioms dilate

end
end MIPStar.Connes.Mux
