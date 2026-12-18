module

public import Connes.SquareTrial
public import Connes.CrownWitness

@[expose] public section
/-! A supported four-answer payload allowing rows on either side. -/
namespace MIPStar.Connes.Weft
open Square Crown
variable {n m : ℕ}

structure Play (n m : ℕ) where
  choices : Fin n → List (Fin m)
  check : Fin n → Fin m → I → I → Bool

structure Trial {d k : ℕ} (c : Play n m) (T : Rect d k) (ε : ℝ) where
  P : Fin n → Obs d
  Q : Fin m → Obs k
  pos : 0 ≤ ε
  test : ∀ x y, y ∈ c.choices x → ∀ a b, c.check x y a b = false →
    32*Square.size ((P x).P a*T*(Q y).P b) ≤ ε

def Forces (c : Play n m) (b : ℕ) : Prop :=
  ∀ {d k r : ℕ} {T : Rect d k} {ε : ℝ}, Trial c T ε → size T = 1 →
    ε ≤ tiny (r+(b+13)) → Witness (tiny r)

def Perfect (c : Play n m) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (S : CoStrategy (Fin n) (Fin m) I I E),
    ∀ x y a b, c.check x y a b = false → S.corr x y a b = 0

end MIPStar.Connes.Weft
