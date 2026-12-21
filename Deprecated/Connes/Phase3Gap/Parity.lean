import Connes.Phase3Gap.Parity
import Deprecated.Connes.SquarePrecision
import Deprecated.Connes.MuxMeasure

/-! Declarations formerly in `Connes.Phase3Gap.Parity` that no main theorem uses. -/

/-! Whole disagreement of two projective bits. In the rectangular representation,
the two error blocks are orthogonal even for unequal local dimensions. -/
namespace MIPStar.Connes.Phase3Gap
open Square Matrix Finset AltPort Mux
noncomputable section
variable {d k : ℕ} {A B X Y : Type} [Fintype A] [Fintype B]

theorem parity_close (p : Meter A d) (q : Meter B k) (T : Rect d k)
    (f : A → Bool) (g : B → Bool) (s : Bool) {G : Game X Y A B} {c : Corr X Y A B}
    {x : X} {y : Y} {r w : ℕ} (hr : ∀ a b, size (p.P a*T*q.P b)^2 = c x y a b)
    (ok : ∀ a b, G.V x y a b = true → f a = g b)
    (hm : missProb G c x y ≤ 2^w * Crown.tiny (r*2+w)) :
    Square.Close (Crown.tiny r) ((p.post f).P s * T) (T * (q.post g).P s) :=
  to_amplitude (w:=w) (rectHSNorm_nonneg _ _) ((parity_le p q T f g s hr ok).trans hm)

end
end MIPStar.Connes.Phase3Gap
