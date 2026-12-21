import Deprecated.Connes.Phase3Small.LoftRead
import Connes.ClipHalf

/-! Two complementary conditional sign tests give a Hermitian mirror.
Rounding that mirror costs a factor two because the two cut estimates
act on orthogonal blocks. -/
namespace MIPStar.Connes.Phase3Small.Ivy
open Square Matrix AltPort Weft
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ}
    {A H : M d} {B C E F : M k}

def single (d : ℕ) : Meter Unit d where
  P _ := 1
  ok := ⟨by simp,by simp,by simp,by simp⟩

def pair (p : IsStarProjection A) : Meter Bool d where
  P x := if x then A else 1-A
  ok := by
    constructor
    · intro x
      cases x
      · exact p.one_sub.isSelfAdjoint.isHermitian.eq
      · exact p.isSelfAdjoint.isHermitian.eq
    · intro x
      cases x
      · exact p.one_sub.isIdempotentElem.eq
      · exact p.isIdempotentElem.eq
    · intro x y n
      cases x <;> cases y
      · exact False.elim (n rfl)
      · simp [Matrix.sub_mul,p.isIdempotentElem.eq]
      · simp [Matrix.mul_sub,p.isIdempotentElem.eq]
      · exact False.elim (n rfl)
    · simp

end
end MIPStar.Connes.Phase3Small.Ivy
