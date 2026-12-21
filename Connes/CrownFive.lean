import Connes.CrownAverage

/-! CROWN §2, FINITE2 (4). Add the ten inequalities and remove the three
extra copies of each single square. There are five cyclic subgroups. -/
namespace MIPStar.Connes.Crown

open Finset AltPort Grid

noncomputable section

namespace Base

variable {d : ℕ} [NeZero d] {δ : ℝ} {B : Base d}

/-- Sum of the five symmetrized residuals. -/
def lap (B : Base d) (X : CMatrix d) := ∑ i, loss (B.H i) X

omit [NeZero d] in
theorem Inputs.local19 (h : B.Inputs δ) (i j : Fin 5) :
    Local (512*δ) (B.H i) (B.H j) :=
  ⟨h.pairs i j,(h.orders i).mono (by linarith [h.pos]),(h.orders j).mono (by linarith [h.pos])⟩

end Base

end
end MIPStar.Connes.Crown
