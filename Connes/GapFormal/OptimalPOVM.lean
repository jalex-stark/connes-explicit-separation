import Connes.GapFormal.TraceDual

/-! Dinur/paper/costdecode.tex, complementary slackness for the
square roots themselves. Works for null spaces and tied optima. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open scoped Classical
namespace Optimize
open HS Channel
variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Vanishing squared Frobenius norm implies a zero matrix (sec:label). -/
lemma frobenius_zero (X : Matrix ι κ ℂ) (h : sqF X = 0) : X = 0 := by
  have g := dotProduct_star_self_eq_zero.mp
    ((dot_sq (flat X)).trans (by rw [flat_sq,h]; simp))
  ext i j
  exact congrFun g (i,j)

/-- Positive factors of zero trace product give square root annihilation (sec:label). -/
lemma trace_zero {X Y : Op ι} (h : 0 ≤ X) (k : 0 ≤ Y) (g : tr (X*Y) = 0) :
    root h * Y = 0 := by
  have p : root h * root k = 0 := by
    apply frobenius_zero
    rw [sqF,dot,conjTranspose_mul,root_star,root_star,← Matrix.mul_assoc,cycle]
    simpa only [Matrix.mul_assoc,← Matrix.mul_assoc (root k) (root k),root_sq,rotate Y X] using g
  rw [← root_sq k,← Matrix.mul_assoc,p,Matrix.zero_mul]

/-- The primal and dual objects used in the whole-label measurement (sec:label). -/
structure Solution (D : A → Op ι) where
  T : POVM A ι
  Z : Op ι
  lower : ∀ a, D a ≤ Z
  slack : ∀ a, root (T.posSemidef a).nonneg * Z = root (T.posSemidef a).nonneg * D a

/-- Construct an optimal measurement with an explicit dual certificate (sec:label). -/
theorem solve [Nonempty A] (D : A → Op ι) (h : ∀ a, 0 ≤ D a) :
    Nonempty (Solution D) := by
  obtain ⟨T,g⟩ := attained D
  refine ⟨⟨T,dual D T,fun a => dual_bound D T a h g,fun a => ?_⟩⟩
  have e := trace_zero (T.posSemidef a).nonneg
    (sub_nonneg.mpr (dual_bound D T a h g)) (slack_score D T a h g)
  rwa [Matrix.mul_sub,sub_eq_zero] at e

namespace Solution
variable {D : A → Op ι} (m : Solution D)

/-- Pass from square root slackness to slackness of the full effect (sec:label). -/
lemma full (a : A) : m.T.E a * m.Z = m.T.E a * D a := by
  have h := congrArg (root (m.T.posSemidef a).nonneg * ·) (m.slack a)
  simpa only [← Matrix.mul_assoc,root_sq] using h

end Solution
#print axioms trace_zero
#print axioms solve
end Optimize
end MIPStar.GapFormal.ScalePrice
