module

public import Connes.Dilate.Blocks

@[expose] public section
/-! Single-player Naimark dilation for SQUARES.md §3. Adapted to the concrete
four-answer format from the single-player proof in LeanMipstar/Game/Projective.lean.
All questions have the same inclusion into a fivefold enlargement. -/
namespace MIPStar.Connes.Dilate

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A single copy for the original space and four copies for the outcomes. -/
abbrev Amp (ι : Type) := ι ⊕ (Fin 4 × ι)

/-- The common state inclusion for every question to this player. -/
def J (ι : Type) [DecidableEq ι] : Matrix (Amp ι) ι ℂ := includeTop ι (Fin 4 × ι)

theorem J_iso : (J ι)ᴴ * J ι = 1 := includeTop_iso

/-- Stack four Gram factors into a single isometry. -/
theorem stack (E : POVM (Fin 4) ι) :
    ∃ W : Matrix (Fin 4 × ι) ι ℂ,
      Wᴴ * W = 1 ∧ ∀ a, Wᴴ * coord (Prod.fst : Fin 4 × ι → Fin 4) a * W = E.E a := by
  have hR0 (a) : ∃ R : Matrix ι ι ℂ, E.E a = Rᴴ * R :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (E.posSemidef a).nonneg
  choose R hR using hR0
  let W : Matrix (Fin 4 × ι) ι ℂ := Matrix.of fun p j => R p.1 p.2 j
  have h (a : Fin 4) : Wᴴ * coord (Prod.fst : Fin 4 × ι → Fin 4) a * W = E.E a := by
    rw [hR a,Matrix.mul_assoc]
    ext i j
    simp only [W,coord,Matrix.mul_apply,conjTranspose_apply,of_apply,diagonal_apply,
      Fintype.sum_prod_type,Prod.mk.injEq]
    simp [ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
  refine ⟨W,?_,h⟩
  have hs : ∑ a, coord (Prod.fst : Fin 4 × ι → Fin 4) a = 1 := (coord_family _).total
  calc
    Wᴴ * W = Wᴴ * (∑ a, coord (Prod.fst : Fin 4 × ι → Fin 4) a) * W := by
      rw [hs,Matrix.mul_one]
    _ = ∑ a, Wᴴ * coord (Prod.fst : Fin 4 × ι → Fin 4) a * W := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
    _ = 1 := by simp only [h,E.sum_eq_one]

/-- The projective family compresses to every effect of the initial POVM. -/
theorem dilate (E : POVM (Fin 4) ι) :
    ∃ P : Fin 4 → Matrix (Amp ι) (Amp ι) ℂ,
      Family P ∧ ∀ a, (J ι)ᴴ * P a * J ι = E.E a := by
  obtain ⟨W,hW,h⟩ := stack E
  let f : Amp ι → Fin 4 := Sum.elim (fun _ => 0) Prod.fst
  refine ⟨_, (coord_family f).conj (rotation W) (rotation_adj W) (rotation_sq hW), ?_⟩
  intro a
  exact (compress_rotation W (fun _ => 0) Prod.fst a).trans (h a)

#print axioms J_iso
#print axioms dilate

end
end MIPStar.Connes.Dilate
