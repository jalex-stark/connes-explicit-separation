import Connes.Binary.Main

/-! Declarations formerly in `Connes.Binary.Main` that no main theorem uses. -/

/-! Explicit obstructions to perfect commuting versus finite-dimensional
separations for the trusted finite game description. -/
namespace MIPStar.Connes.Binary

noncomputable section

section General

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {W K : ℝ}

end General

theorem symbols_eq (C : CGame) :
    symbols C = max 1 (2 * ((C.nX : ℝ) + C.nY)) := by
  simp only [symbols,count,Literal,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

/-- Commuting perfection for binary outputs implies classical and finite-dimensional
perfection, even with different question sets. -/
theorem binary (C : CGame) (ha : C.nA ≤ 2) (hb : C.nB ≤ 2) (hc : C.coValue = 1) :
    C.cValue = 1 ∧ C.qValue = 1 :=
  ⟨(binary_perfect C ha hb hc).values.1, (binary_perfect C ha hb hc).values.2.1⟩

#print axioms binary

end
end MIPStar.Connes.Binary
