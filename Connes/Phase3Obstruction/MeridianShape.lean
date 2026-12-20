import Connes.Phase3Obstruction.ArcTest

/-!
An eight-vector inequality for three cyclically related commutators.
As in PrismSquare the numbers come from a small Gram matrix. The
extra inverse translates permit a correction term whose cyclic sum
is nonnegative. Rational elimination gives the eight squares below.
-/
namespace MIPStar.Connes.Phase3Obstruction.Meridian
open Crown
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def correction (m : Form E) (a b u v : E) :=
  4*(m.dot a a+2*m.dot a b)+4*(m.dot a u+m.dot a v+m.dot b u)+
    (m.dot u u+2*m.dot u v)

theorem cycle (m : Form E) (a b c u v w : E) :
    0 ≤ correction m a b u v + correction m b c v w + correction m c a w u := by
  have p := m.pos ((2:ℝ) • (a+b+c)+(u+v+w))
  simp only [correction,m.add,m.add',m.scale,m.scale',m.flip] at p ⊢
  linarith only [p]

theorem geometric (m : Form E) (a b z x y h u v : E)
    (h₁ : m.dot a a = m.dot (b-h) (b-h))
    (h₂ : m.dot a a = m.dot u u)
    (h₄ : m.dot (z-y) (z-y) = m.dot (x-h) (x-h))
    (h₅ : m.dot b b = m.dot v v)
    (h₇ : m.dot z z = m.dot (a-x) (a-x))
    (h₈ : m.dot z z = m.dot (b-y) (b-y))
    (h₉ : m.dot (a-z) (a-z) = m.dot (y-h) (y-h))
    (h₁₂ : m.dot y y = m.dot (a-h) (a-h))
    (h₁₅ : m.dot h h = m.dot (a-v) (a-v)) :
    1000*m.dot z z + 180*correction m a b u v ≤
      3602*m.dot a a + 2688*m.dot b b + 360*(m.dot a u-m.dot b v) +
      720*(m.dot (z-y) (z-y)-m.dot b b) +
      263*(m.dot (x-y) (x-y)-m.dot (a-b) (a-b)) +
      536*(m.dot (z-h) (z-h)-m.dot (b-u) (b-u)) := by
  have p0 := m.pos ((184:ℝ) • a - (180:ℝ) • b - (180:ℝ) • u + (187:ℝ) • v)
  have p1 := m.pos ((512:ℝ) • b - (540:ℝ) • a + (1447:ℝ) • u)
  have p2 := m.pos ((581360:ℝ) • b - (403519:ℝ) • a + (254672:ℝ) • y - (454358:ℝ) • h)
  have p3 := m.pos ((180985977:ℝ) • a - (226149040:ℝ) • z + (98831200:ℝ) • x + (71019344:ℝ) • y + (103513594:ℝ) • h)
  have p4 := m.pos ((35279473777:ℝ) • z + (38445336800:ℝ) • x - (46577725754:ℝ) • y - (56741695606:ℝ) • h)
  have p5 := m.pos ((2775939908131:ℝ) • x - (1737822970231:ℝ) • y - (2313705123450:ℝ) • h)
  have p6 := m.pos ((23189756464123:ℝ) • y + (4744002383077:ℝ) • h)
  have p7 := m.pos ((1:ℝ) • h)
  simp only [correction,m.add,m.add',m.sub,m.sub',m.scale,m.scale',m.flip]
    at p0 p1 p2 p3 p4 p5 p6 p7 h₁ h₂ h₄ h₅ h₇ h₈ h₉ h₁₂ h₁₅ ⊢
  linarith only [p0,p1,p2,p3,p4,p5,p6,p7,h₁,h₂,h₄,h₅,h₇,h₈,h₉,h₁₂,h₁₅]

#print axioms geometric
#print axioms cycle
end MIPStar.Connes.Phase3Obstruction.Meridian
