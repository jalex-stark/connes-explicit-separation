import Connes.Phase3Obstruction.FlintCosts

/-! Separate the two Young coefficients in BendPair. Only one
direction pays the large quadratic error. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open Crown
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Form E)

def factor (g h : ℝ) := 1+(1-g)/27+(1-h)/85

theorem pair (x y r s : E) {g h p q z : ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ h)
    (t : g*b.dot r r + h*b.dot s s ≤ b.dot (r+s) (r+s) + z)
    (m : b.dot (x-r) (x-r) ≤ p) (n : b.dot (y-s) (y-s) ≤ q) :
    (factor g h*g-(g+h-g*h)/85)*b.dot x x + (factor g h*h-(g+h-g*h)/27)*b.dot y y ≤
      factor g h*b.dot (x+y) (x+y) + (29*p+87*q+z) := by
  have a := b.square (-27) (x-r) (x+y-g • x)
  have c := b.square (-85) (y-s) (x+y-h • y)
  have f := b.pos ((x-r)-(y-s))
  have u := mul_nonneg hg (b.pos (x-r))
  have v := mul_nonneg hh (b.pos (y-s))
  unfold factor
  simp only [b.add,b.sub,b.add',b.sub',b.scale,b.scale',b.flip y x,b.flip r x,
    b.flip s x,b.flip r y,b.flip s y,b.flip s r] at a c f u v t m n ⊢
  linarith only [a,c,f,u,v,t,m,n]

theorem flatPair (x y r s : E) {p q z : ℝ}
    (t : 999/1000*b.dot r r + 999/1000*b.dot s s ≤ b.dot (r+s) (r+s) + z)
    (m : b.dot (x-r) (x-r) ≤ p) (n : b.dot (y-s) (y-s) ≤ q) :
    (9923/10000)*b.dot x x + (9923/10000)*b.dot y y ≤
      b.dot (x+y) (x+y) + (152*(p+q)+z) := by
  have a := b.square (-150) (x-r) (x+y-(999/1000:ℝ) • x)
  have c := b.square (-150) (y-s) (x+y-(999/1000:ℝ) • y)
  have f := b.pos ((x-r)-(y-s))
  have u := b.pos (x-r)
  have v := b.pos (y-s)
  have w := b.pos (x-y)
  simp only [b.add,b.sub,b.add',b.sub',b.scale,b.scale',b.flip y x,b.flip r x,
    b.flip s x,b.flip r y,b.flip s y,b.flip s r] at a c f u v w t m n ⊢
  linarith only [a,c,f,u,v,w,t,m,n,b.pos x,b.pos y]

#print axioms pair
#print axioms flatPair
end
end MIPStar.Connes.Phase3Obstruction.Flint
