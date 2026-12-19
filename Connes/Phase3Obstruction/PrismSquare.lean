import Connes.Phase3Obstruction.FareReach

/-!
A seven-point inequality. The six vectors are measured from the
common base point. In order they correspond to actions by R, T, TR,
S, SR and TS. The sums of squares were found by optimizing the
finite Gram matrix, then factoring a rational dual by elimination.
All equalities and inequalities are checked below.
-/
namespace MIPStar.Connes.Phase3Obstruction.Prism
open Crown
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem geometric (m : Form E) (z b v a u q : E)
    (h₁ : m.dot z z = m.dot (b-v) (b-v))
    (h₂ : m.dot a a = m.dot (b-q) (b-q))
    (h₃ : m.dot (z-a) (z-a) = m.dot (v-q) (v-q))
    (h₄ : m.dot z z = m.dot (a-u) (a-u))
    (h₅ : m.dot v v = m.dot (a-q) (a-q))
    (h₆ : m.dot (z-v) (z-v) = m.dot (u-q) (u-q)) :
    100*m.dot z z ≤ 222*m.dot a a + 138*m.dot b b +
      138*m.dot (z-u) (z-u) + 222*m.dot (z-v) (z-v) := by
  have p := m.pos ((259:ℝ) • b + (17:ℝ) • v - (138:ℝ) • q)
  have r := m.pos ((259:ℝ) • u + (17:ℝ) • a - (138:ℝ) • q - (138:ℝ) • z)
  have s := m.pos ((17064:ℝ) • v - (21756:ℝ) • z + (11411:ℝ) • q)
  have t := m.pos ((17064:ℝ) • a - (6719:ℝ) • z + (11411:ℝ) • q)
  have l := m.pos ((2:ℝ) • q - z)
  have k := m.pos z
  simp only [m.add,m.add',m.sub,m.sub',m.scale,m.scale',m.flip]
    at p r s t l h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  linarith only [p,r,s,t,l,k,h₁,h₂,h₃,h₄,h₅,h₆]

#print axioms geometric
end MIPStar.Connes.Phase3Obstruction.Prism
