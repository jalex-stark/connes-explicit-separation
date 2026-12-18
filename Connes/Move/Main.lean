module

public import Connes.Move.Widen
public import Connes.Move.Regular

@[expose] public section
/-! Transfer from the stacked algebra to a common padded dimension, FINITE2.md §7. -/
namespace MIPStar.Connes.Move

open Matrix ThomGame.Analysis
noncomputable section

/-- The two tests (20) and the intertwiner bounds (17) imply regularity on
the padded unitary tuple. The padding depends only on d. -/
theorem transfer {d m h : ℕ} [NeZero d] [NeZero m] [NeZero h]
    (U : Fin h → UnitaryMatrix d) (W : Fin (h+h) → UnitaryMatrix m)
    (Y : Matrix (Fin m) (Fin d) ℂ) (D : StarSubalgebra ℂ (CMatrix m))
    (hD : Recovered (h := h) d W D) (hy : IsStarProjection (Yᴴ*Y))
    (hc : matrixTraceReal d (1-Yᴴ*Y) ≤ 21*(1/2)^140)
    (hi : matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1/2)^344) :
    ∃ A, Crown.Regular (fun j => pad d (U j)) A := by
  obtain ⟨Z,hz,hd,hj,ht⟩ := hD.prepare U hy hc hi
  exact ⟨_,hD.scale.regular hz hd hj ht⟩

#print axioms transfer

end
end MIPStar.Connes.Move
