module

public import Connes.CrownFinish

@[expose] public section
/-! FINITE2 §8 for arbitrary tuple lengths. The two regular algebras are
independent. We only use the inclusion of generators and a bound on what
the inverse compressor actions do to small displacements. -/
namespace MIPStar.Connes.SixReturn

open Crown ThomGame.Analysis ConnesALT ConnesRound Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d h k : ℕ}

/-- Hypotheses on two tuples. The parameters a, b, p are in units of tol.
The first two bound the single-entry costs. The last bounds the propagated cost. -/
structure Control (H : Fin h → UnitaryMatrix d) (G : Fin k → UnitaryMatrix d)
    (a b p : ℝ) : Prop where
  root_bound : 0 ≤ a ∧ 4*(h : ℝ) ≤ a^2
  full_bound : 0 ≤ b ∧ 4*(k : ℝ) ≤ b^2
  nonneg : 0 ≤ p
  included : ∀ i, H i ∈ Set.range G
  push : ∀ X, matrixOpNorm X ≤ 1 → (∀ i, disp (H i) X ≤ a*tol) →
    ∀ j i, disp (H i) (act (G j)⁻¹ X) ≤ p*tol

/-- A single displacement tolerance dominating all three scaled bounds. -/
def scale (a b p : ℝ) : ℝ := (a + b + p + 1) * tol

namespace Control

variable {a b p : ℝ} {H : Fin h → UnitaryMatrix d} {G : Fin k → UnitaryMatrix d}
    {A D : StarSubalgebra ℂ (CMatrix d)} {V : Fin k → UnitaryMatrix d}
    (c : Control H G a b p)

include c

theorem bounds :
    tol ≤ scale a b p ∧ a*tol ≤ scale a b p ∧
    b*tol ≤ scale a b p ∧ p*tol ≤ scale a b p := by
  have u := mul_nonneg c.root_bound.1 tol_pos.le
  have v := mul_nonneg c.full_bound.1 tol_pos.le
  have w := mul_nonneg c.nonneg tol_pos.le
  unfold scale
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [tol_pos,u,v,w]

theorem positive : 0 < scale a b p := tol_pos.trans_le c.bounds.1

variable [NeZero h] [NeZero k]

theorem nested (u : Regular H A) (v : Regular G D)
    (x : UnitaryMatrix d) (hx : x.val ∈ D) :
    ∃ y ∈ A, q (x.val-y) ≤ (2^11 * scale a b p)^2 := by
  have hn := matrixOpNorm_unitary_le x
  have he (i) : disp (H i) x.val ≤ scale a b p := by
    obtain ⟨j,hj⟩ := c.included i
    rw [← hj]
    exact (v.single hx hn j b c.full_bound.1 c.full_bound.2).trans c.bounds.2.2.1
  obtain ⟨y,hy,_,hm⟩ := u.to_alg hn he
  refine ⟨y,hy,(hs_le_iff.mp (hm.trans ?_)).1⟩
  linarith only [c.bounds.1,c.positive]

omit [NeZero h] in
/-- Correct each inverse generator to an exact commutant unitary. -/
theorem edit [NeZero d] (v : Regular G D) :
    ∃ V : Fin k → UnitaryMatrix d, (∀ j, ∀ Z ∈ D, (V j).val*Z = Z*(V j).val) ∧
      ∀ j, Near (2 * scale a b p) (G j)⁻¹ (V j) := by
  have f (j) := Block.correct D (G j)⁻¹ (e := scale a b p) c.positive.le (by
    intro x hx
    rw [sq_comm,disp_inv]
    exact pow_le_pow_left₀ (disp_pos _ _) ((v.single hx (matrixOpNorm_unitary_le _)
      j b c.full_bound.1 c.full_bound.2).trans c.bounds.2.2.1) _)
  choose V hz hm using f
  exact ⟨V,hz,fun j => Near.of_sq (by linarith only [c.positive]) (hm j)⟩

omit [NeZero k] in
theorem forward (u : Regular H A) (e : ∀ j, Near (2 * scale a b p) (G j)⁻¹ (V j))
    (j : Fin k) (X : CMatrix d) (hx : X ∈ A) (hn : matrixOpNorm X ≤ 1) :
    ∃ Y ∈ A, q (act (V j) X - Y) ≤ (2^11 * scale a b p)^2 := by
  have he := c.push X hn (fun i => u.single hx hn i a c.root_bound.1 c.root_bound.2) j
  obtain ⟨Y,hY,_,m⟩ := u.to_alg ((act_op _ _).le.trans hn) he
  have l := (triangle _ _ Y).trans (add_le_add ((e j).symm.action hn) m)
  refine ⟨Y,hY,(hs_le_iff.mp (l.trans ?_)).1⟩
  linarith only [c.bounds.1,c.bounds.2.2.2,c.positive]

omit [NeZero h] in
theorem test (v : Regular G D) (e : ∀ j, Near (2 * scale a b p) (G j)⁻¹ (V j))
    (X : CMatrix d) (hn : matrixOpNorm X ≤ 1)
    (hw : ∀ j, q (bracket (V j).val X) ≤
      (4*(2^11 * scale a b p + 2*(2^11 * scale a b p)))^2) :
    ∃ Y ∈ D, q (X-Y) ≤ (2^25 * scale a b p)^2 := by
  have hd (j) : disp (G j) X ≤ 24580 * scale a b p := by
    have t := hw j
    rw [sq_comm] at t
    have r := (sq_le_sq₀ (disp_pos _ _) (by linarith only [c.positive] :
      0 ≤ 4*(2^11 * scale a b p + 2*(2^11 * scale a b p)))).mp t
    rw [← disp_inv]
    linarith only [r,(e j).disp hn]
  obtain ⟨Y,hY,_,m⟩ := v.to_alg hn hd
  exact ⟨Y,hY,(hs_le_iff.mp (m.trans (by linarith only [c.bounds.1,c.positive]))).1⟩

#print axioms nested
#print axioms edit
#print axioms forward
#print axioms test

end Control
end
end MIPStar.Connes.SixReturn
