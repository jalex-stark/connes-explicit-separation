import Deprecated.Connes.Phase3Obstruction.SteepMain
import Connes.Phase3Obstruction.TangentAxis
import Deprecated.Connes.Phase3Obstruction.Exchange

/-!
Transport the quadratic grid inequalities directly on the two
squared losses. For errors x-r and y-s, the linear terms are paired
with x+y-gx and x+y-hy respectively. This retains the cancellations
between the line and Laplacian terms.
-/
namespace MIPStar.Connes.Phase3Obstruction.Bend
open Crown
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Form E)

theorem pair (x y r s : E) {g h p z : ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ h)
    (t : g*b.dot r r + h*b.dot s s ≤ b.dot (r+s) (r+s) + z)
    (m : b.dot (x-r) (x-r) + b.dot (y-s) (y-s) ≤ p) :
    (72*g - (h-g+g^2))*b.dot x x + (72*h - (g-h+h^2))*b.dot y y ≤
      (72+(2-g-h))*b.dot (x+y) (x+y) + 72*(74*p+z) := by
  have a := b.square (-72) (x-r) (x+y-g • x)
  have c := b.square (-72) (y-s) (x+y-h • y)
  have f := b.pos ((x-r)-(y-s))
  have u := mul_nonneg hg (b.pos (x-r))
  have v := mul_nonneg hh (b.pos (y-s))
  simp only [b.add,b.sub,b.add',b.sub',b.scale,b.scale',b.flip y x,b.flip r x,
    b.flip s x,b.flip r y,b.flip s y,b.flip s r] at a c f u v t m ⊢
  linarith only [a,c,f,u,v,t,m]

end
end MIPStar.Connes.Phase3Obstruction.Bend
