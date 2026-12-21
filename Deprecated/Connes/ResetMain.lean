import Connes.ResetMain

/-! Declarations formerly in `Connes.ResetMain` that no main theorem uses. -/

/-! RESET §7. A finite tuple for the modified Markov operator. It
reduces the original partition exactly. -/
namespace MIPStar.Connes.Reset

open AltPort Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {m n : ℕ} {E D : Fin n → CMatrix m}

namespace System
variable (S : System E D)

end System

theorem exists_reset [NeZero m] (E D : Fin n → CMatrix m) (hp : ∀ i, IsStarProjection (E i))
    (ho : Pairwise (fun i j => E i * E j = 0)) (ht : ∑ i, E i = 1)
    (hd : ∀ i, 0 ≤ D i) (hl : ∀ i, D i ≤ E i) :
    ∃ l, NeZero l ∧ ∃ R : Fin l → UnitaryMatrix m, Remedy.Reset E D R := by
  let S : System E D := ⟨hp,ho,ht,hd,hl,fun i => pool (hp i)⟩
  exact ⟨Fintype.card S.sample,⟨Fintype.card_pos.ne'⟩,S.tuple,S.verified⟩

#print axioms exists_reset
end
end MIPStar.Connes.Reset
