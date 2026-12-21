import Connes.WordPush.Smooth
import Connes.Direct.Test

/-!
# Correcting whole words

The inverse letters need not have simultaneous corrections. The
uniform action bound and the correction lemma give a unitary in
the commutant for each whole word at a cost independent of its
length, up to the channel tolerance times that length.
-/
namespace MIPStar.Connes.WordPush

open Crown AltPort
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X Y Z : CMatrix d} {r e : ℝ}

open Terminal (Regular Profile)
variable {β : ℝ} {H : Fin 5 → UnitaryMatrix d} {G : Fin 9 → UnitaryMatrix d}
variable {p : Profile} {A B : StarSubalgebra ℂ (CMatrix d)}

open Matrix ConnesSeven ConnesALT ConnesRound
variable {δ : ℝ}

structure Inputs (H : Fin 5 → UnitaryMatrix d) (G : Fin 9 → UnitaryMatrix d) (β : ℝ) : Prop where
  lamps : Thermal.Ready H β
  full : Thermal.Ready G β
  sub : ∀ i, H i ∈ Set.range G
  press : Push H G β

theorem Inputs.nonneg (t : Inputs H G β) : 0 ≤ β := by
  obtain ⟨_,_,_,c⟩ := t.full
  exact c.beta_nonneg

end
end MIPStar.Connes.WordPush
