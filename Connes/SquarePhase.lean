module

public import Connes.SquareAnti

@[expose] public section
/-! SQUARES §3.1. Signed commutation through words, using a mirror only
for the suffix of the earlier replacement. -/
namespace MIPStar.Connes.Square

open Matrix ThomGame.Analysis
noncomputable section
variable {d k : ℕ} {ε a b : ℝ} {T : Rect d k} {x y z : U d} {v : U k} {f g : Bool}

/-- Sign change of a unitary. -/
def twist (f : Bool) (x : U d) := if f then -x else x

theorem twist_mul (f : Bool) (x y : U d) : twist f (x*y) = twist f x*y := by
  cases f <;> simp [twist]

theorem mul_twist (f : Bool) (x y : U d) : twist f (x*y) = x*twist f y := by
  cases f <;> simp [twist]

theorem twist_xor (f g : Bool) (x : U d) : twist f (twist g x) = twist (f ^^ g) x := by
  cases f <;> cases g <;> simp [twist]

theorem twist_inv (f : Bool) (x : U d) : (twist f x)⁻¹ = twist f x⁻¹ := by
  cases f <;> simp [twist]

theorem L_twist (f : Bool) (x : U d) (X : Rect d k) :
    L (twist f x) X = pm f • L x X := by
  cases f <;> simp [pm,twist,L_neg]

theorem AtVec.signed (h : AtVec T a x y) (f : Bool) :
    AtVec T a (twist f x) (twist f y) := by
  cases f
  · exact h
  · exact h.neg

/-- Signed commutator law measured only on T. -/
def Slide (T : Rect d k) (a : ℝ) (x y : U d) (f : Bool) :=
  AtVec T a (x*y) (twist f (y*x))

namespace Slide

theorem mono (h : Slide T a x y f) (p : a ≤ b) : Slide T b x y f := AtVec.mono h p

theorem append (h : Slide T a x y f) (m : Slide T b x z g) (t : Step ε T T z v) :
    Slide T (a+2*ε+b) x (y*z) (f ^^ g) := by
  have l := AtVec.right h t
  have r := (AtVec.left m y).signed f
  rw [← mul_assoc] at r
  rw [← twist_mul] at l
  have j := l.trans r
  rw [← mul_twist,twist_xor,← mul_assoc y z,mul_assoc x y z] at j
  exact j

theorem prepend (h : Slide T a x z f) (m : Slide T b y z g) (t : Step ε T T y v) :
    Slide T (b+(a+2*ε)) (x*y) z (f ^^ g) := by
  have l := AtVec.left m x
  have r := (AtVec.right h t).signed g
  rw [← mul_twist, ← mul_assoc, ← mul_assoc] at l
  have j := l.trans r
  rw [← twist_mul,twist_xor,Bool.xor_comm g, mul_assoc z x y] at j
  exact j

end Slide

#print axioms Slide.append
#print axioms Slide.prepend

end
end MIPStar.Connes.Square
