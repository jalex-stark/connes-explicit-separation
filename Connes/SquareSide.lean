module

public import Connes.SquareInference

@[expose] public section
/-! LINEAR §2. Endpoint and sign conventions in the three matchings. -/
namespace MIPStar.Connes.Square

open Win
noncomputable section

abbrev K := Fin 2

/-- An unoriented side of a matching. -/
def OnSide (i j : I) (m : J) (p : K) : Prop :=
  (ends m p = (i,j) ∨ ends m p = (j,i))

instance (i j : I) (m : J) (p : K) : Decidable (OnSide i j m p) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem OnSide.flip {i j : I} {m : J} {p : K} (a : OnSide i j m p) :
    OnSide j i m p := Or.symm a

theorem different : ∀ i j m p, OnSide i j m p → i ≠ j := by decide

theorem joins : ∀ i j m p, OnSide i j m p → plus i j = move m := by decide

theorem misses : ∀ i j m p q a, OnSide i j m p →
    together i j a ≠ decide (q = p) →
    gray a ≠ (ends m q).1 ∧ gray a ≠ (ends m q).2 := by decide

theorem aligned : ∀ i j m p a b, OnSide i j m p →
    together i j a ≠ decide (side (some m) b = p) → sign a m ≠ colsign b m 0 := by decide

end
end MIPStar.Connes.Square
