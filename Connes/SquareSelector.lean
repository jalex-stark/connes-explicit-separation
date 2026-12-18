module

public import Connes.SquareOrigin

@[expose] public section
/-! LINEAR §2. A pair of complementary Bob projections which distinguish
two coordinates. They need not commute with the second box sign. -/
namespace MIPStar.Connes.Square

open ThomGame.Analysis Win Matrix
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} {i j : I}

/-- The first or second cell of row zero suffices. -/
def sep (i j : I) : J := if ch i 0 = ch j 0 then 1 else 0

def chosen (i j : I) : Bits := fun a => decide (sign a (sep i j) = ch i (sep i j))

def chosenB (i j : I) : Bits :=
  fun b => decide (colsign b (sep i j) 0 = ch i (sep i j))

theorem sep_flip : ∀ i j, sep i j = sep j i := by decide

theorem chosen_yes : ∀ i j, chosen i j (gray i) = true := by decide
theorem chosen_no : ∀ i j, i ≠ j → chosen i j (gray j) = false := by decide
theorem chosen_opp : ∀ i j, i ≠ j → ∀ b, chosenB j i b = !(chosenB i j b) := by decide

namespace Magic
variable (g : Magic T ε)

def W (i j : I) := (g.q (sep i j)).pick (chosenB i j)

theorem Wproj (i j : I) : IsStarProjection (g.W i j) := Obs.pick_proj _ _

theorem complement (h : i ≠ j) : g.W i j + g.W j i = 1 := by
  rw [W,W,sep_flip j i,funext (chosen_opp i j h)]
  exact Obs.pick_not _ _

theorem selector (i j : I) :
    Close ε ((g.p 0).pick (chosen i j) * T) (T * g.W i j) := by
  apply select g.pos
  intro a b h
  apply g.test
  intro e
  apply h
  rw [chosen,chosenB,e]

theorem W_keep (i j : I) : Close ε (g.atC i) (g.atC i * g.W i j) := by
  have a := (g.selector i j).lproj ((g.p 0).Eproj i)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Obs.E, Obs.pick, Obs.at_left,chosen_yes] at a
  simpa only [bit,ite_true,one_smul] using! a

theorem W_drop (h : i ≠ j) : Close ε 0 (g.atC j * g.W i j) := by
  have a := (g.selector i j).lproj ((g.p 0).Eproj j)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Obs.E, Obs.pick, Obs.at_left,chosen_no i j h] at a
  simpa only [bit,Bool.false_eq_true,ite_false,zero_smul,Matrix.zero_mul] using! a

/-- Project by the pair *before* spending the comparison error. -/
theorem W_pair (h : i ≠ j) :
    Close ε (g.atC i) ((g.atC i+g.atC j)*g.W i j) := by
  let p := g.p 0
  have hp : IsStarProjection (p.E i + p.E j) := by
    constructor
    · change (_ + _) * (_ + _) = _
      rw [add_mul,mul_add,mul_add,p.Eorth h,p.Eorth h.symm,
        (p.Eproj i).isIdempotentElem.eq,(p.Eproj j).isIdempotentElem.eq,zero_add,add_zero]
    · rw [IsSelfAdjoint,star_add,(p.Eproj i).isSelfAdjoint,(p.Eproj j).isSelfAdjoint]
  have a := (g.selector i j).lproj hp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,add_mul,Obs.E,Obs.E,Obs.pick,
    Obs.at_left,Obs.at_left,chosen_yes,chosen_no i j h,Matrix.add_mul] at a
  simpa only [bit,ite_true,Bool.false_eq_true,ite_false,one_smul,zero_smul,add_zero,
    Matrix.add_mul,Matrix.zero_mul] using! a

#print axioms W_pair

end Magic
end
end MIPStar.Connes.Square
