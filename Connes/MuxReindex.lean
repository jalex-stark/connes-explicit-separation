module

public import Connes.MuxBlocks
public import Connes.GyzInterface

@[expose] public section
/-! Basis changes in SQUARES.md §3 preserve both the projection relations and
the unnormalized Hilbert–Schmidt norm. -/
namespace MIPStar.Connes.Mux

open Matrix ThomGame.Analysis
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Number the rows and columns by finite intervals. -/
def asFin (T : Matrix ι κ ℂ) : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) ℂ :=
  reindex (Fintype.equivFin ι) (Fintype.equivFin κ) T

theorem asFin_mul {ν : Type} [Fintype ν] (T : Matrix ι κ ℂ) (U : Matrix κ ν ℂ) :
    asFin T * asFin U = asFin (T*U) :=
  reindexLinearEquiv_mul ℂ ℂ (Fintype.equivFin ι) (Fintype.equivFin κ)
    (Fintype.equivFin ν) T U

theorem asFin_norm (T : Matrix ι κ ℂ) :
    rectHSNorm 1 (asFin T) = rectHSNorm 1 T := rectHSNorm_reindex _ _ _ _

variable {α : Type} [Fintype α] [DecidableEq ι] {P : α → Matrix ι ι ℂ}

/-- The transpose of a projective measurement is again projective. -/
theorem Family.flip (h : Family P) : Family (fun a => (P a)ᵀ) := by
  constructor
  · intro a
    rw [transpose_conjTranspose,← conjTranspose_transpose,h.adj]
  · intro a
    rw [← transpose_mul,h.idem]
  · intro a b hab
    rw [← transpose_mul,h.orth b a hab.symm,transpose_zero]
  · rw [← transpose_sum,h.total,transpose_one]

theorem Family.toFin (h : Family P) : Family (fun a => asFin (P a)) := by
  constructor
  · intro a
    rw [asFin,conjTranspose_reindex,h.adj]
  · intro a
    rw [asFin_mul,h.idem]
  · intro a b hab
    rw [asFin_mul,h.orth a b hab]
    rfl
  · let F := reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι)
    change ∑ a, F (P a) = 1
    rw [← map_sum,h.total,map_one]

#print axioms asFin_norm
#print axioms Family.flip
#print axioms Family.toFin

end
end MIPStar.Connes.Mux
