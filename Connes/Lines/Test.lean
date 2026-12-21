import Connes.Lines.Powers

/-! FINITE2.md §6. A single contraction can test all matched directions.
We smooth it by G before applying (16). For a matched direction v of
eigenvalue λ the auxiliary vector is δv/(1-λ), a contraction on the line. -/
namespace MIPStar.Connes.Lines

open AltPort Crown
noncomputable section

variable {m h : ℕ} [NeZero m] [NeZero h] (W : Fin h → UnitaryMatrix m)

omit [NeZero m] [NeZero h] in
theorem heat_real (n : ℕ) (t : ℝ) (X : CMatrix m) :
    heat W n (t • X) = t • heat W n X := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

end
end MIPStar.Connes.Lines
