module

public import Connes.DuoSmall

@[expose] public section
/-! DUO §6. Pack four possibly different answer sets into one
alphabet using consecutive intervals. -/
namespace MIPStar.Connes.Duo
open Square

def width (w : I → ℕ) := w 0 + w 1 + w 2 + w 3

def offset (w : I → ℕ) (a : I) :=
  if a=0 then 0 else if a=1 then w 0 else if a=2 then w 0 + w 1 else w 0 + w 1 + w 2

def which (w : I → ℕ) (n : ℕ) : I :=
  if n < w 0 then 0 else if n < w 0 + w 1 then 1
  else if n < w 0 + w 1 + w 2 then 2 else 3

theorem below (w : I → ℕ) (a : I) {n : ℕ} (h : n < w a) :
    offset w a + n < width w ∧ which w (offset w a+n) = a := by
  rcases (by decide : ∀ a : I, a=0 ∨ a=1 ∨ a=2 ∨ a=3) a with
      rfl | rfl | rfl | rfl <;>
    simp only [width,which,show offset w 0 = 0 from rfl,show offset w 1 = w 0 from rfl,
      show offset w 2 = w 0 + w 1 from rfl,
      show offset w 3 = w 0 + w 1 + w 2 from rfl] <;>
    constructor <;> first | omega | split_ifs <;> first | rfl | omega

namespace Book
variable {α : Type} {n k : ℕ} (b : Book α n)

def space (x : J) (a : I) :=
  if b.on (x,a) then
    if b.thin (x,a) then 4*b.count (x,a)+1 else 3*b.count (x,a)+16
  else 1
def Fits (k : ℕ) := ∀ x, width (b.space x) ≤ k
instance (k : ℕ) : Decidable (b.Fits k) := by unfold Fits; infer_instance

end Book
end MIPStar.Connes.Duo
