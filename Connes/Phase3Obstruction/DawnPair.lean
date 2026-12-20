import Connes.Phase3Obstruction.DawnTilt

/-! Keep the two Young prices independent. Their reciprocals
control the losses for the opposite direction. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn
open Crown
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Form E)

theorem payment (x y : E) {u : ℝ} (hu : 0 < u) :
    0 ≤ (1/u) * b.dot x x + 2*b.dot x y + u*b.dot y y := by
  have a := mul_nonneg hu.le (b.square (-(1/u)) x y)
  apply a.trans_eq
  field_simp
  ring

def factor (g h u v : ℝ) := 1+(1-g)*u+(1-h)*v

theorem pair (x y r s : E) {g h p q u v : ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hu : 0 < u) (hv : 0 < v)
    (t : g*b.dot r r + h*b.dot s s ≤ b.dot (r+s) (r+s))
    (m : b.dot (x-r) (x-r) ≤ p) (n : b.dot (y-s) (y-s) ≤ q) :
    (factor g h u v*g-(g+h-g*h)*v)*b.dot x x + (factor g h u v*h-(g+h-g*h)*u)*b.dot y y ≤
      factor g h u v*b.dot (x+y) (x+y) + ((1/u+2)*p+(1/v+2)*q) := by
  have a := payment b (x-r) (x+y-g • x) hu
  have c := payment b (y-s) (x+y-h • y) hv
  have f := b.pos ((x-r)-(y-s))
  have j := mul_nonneg hg (b.pos (x-r))
  have k := mul_nonneg hh (b.pos (y-s))
  have m' := mul_le_mul_of_nonneg_left m (show 0 ≤ 1/u+2 by positivity)
  have n' := mul_le_mul_of_nonneg_left n (show 0 ≤ 1/v+2 by positivity)
  unfold factor
  simp only [b.add,b.sub,b.add',b.sub',b.scale,b.scale',b.flip y x,b.flip r x,
    b.flip s x,b.flip r y,b.flip s y,b.flip s r] at a c f j k t m' n' ⊢
  linarith only [a,c,f,j,k,t,m',n']

#print axioms pair
end
end MIPStar.Connes.Phase3Obstruction.Dawn
