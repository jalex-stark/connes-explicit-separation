module

public import Connes.Ease.Prepare
public import Connes.Ease.Regular

@[expose] public section
/-! Transfer from the stacked algebra to a common padded dimension, FINITE2.md §7. -/
namespace MIPStar.Connes.Ease

open Matrix ThomGame.Analysis
noncomputable section

/-- The two tests (20) and the intertwiner bounds (17) imply regularity on
the padded unitary tuple. The padding depends only on d. -/
theorem transfer {d m h : ℕ} [NeZero d] [NeZero m] [NeZero h]
    (U : Fin h → UnitaryMatrix d) (W : Fin (h+h) → UnitaryMatrix m)
    (Y : Matrix (Fin m) (Fin d) ℂ) (D : StarSubalgebra ℂ (CMatrix m))
    (hD : Refine.Recovered (h := h) d W D) (hy : IsStarProjection (Yᴴ*Y))
    (hc : matrixTraceReal d (1-Yᴴ*Y) ≤ (1/2)^54)
    (hi : matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1/2)^124) :
    ∃ A, Regular (fun j => pad d (U j)) A := by
  obtain ⟨Z,hz,hd,hj,ht⟩ := prepare U hD hy hc hi
  exact ⟨_,regular (recover_scale hD) hz hd hj ht⟩

#print axioms transfer

end
end MIPStar.Connes.Ease
