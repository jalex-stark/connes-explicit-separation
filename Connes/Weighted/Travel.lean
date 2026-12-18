module

public import Connes.Weighted.Channels
public import Connes.Weighted.Source

@[expose] public section
/-! A bound on the price of every pair after a prescribed number of
averaging operations. Convexity prevents any dependence on the number
of words in the expansion of the Markov average. -/
namespace MIPStar.Connes.Weighted

open Crown ThomGame.Analysis FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h n k : ℕ} {D X : CMatrix d} {r t ε : ℝ} {B : Base d}

structure Travel (D : CMatrix d) (r : ℝ) (X : CMatrix d) : Prop where
  pos : 0 ≤ r
  le : ∀ x y, price x y X ≤ (hsNorm ((x.val - y.val)*D) + 2*r)^2

theorem Travel.start (hD : IsSelfAdjoint D) : Travel D 0 (D^2) := by
  refine ⟨le_rfl, fun x y => ?_⟩
  rw [price_sq _ _ hD, mul_zero, add_zero]

theorem Travel.mono (p : Travel D r X) (e : r ≤ t) : Travel D t X := by
  refine ⟨p.pos.trans e, fun x y => (p.le x y).trans ?_⟩
  apply pow_le_pow_left₀ (add_nonneg (hsNorm_nonneg _) (mul_nonneg (by norm_num) p.pos))
  exact add_le_add_right (mul_le_mul_of_nonneg_left e (by norm_num)) _

theorem Travel.move (p : Travel D r X) {u : UnitaryMatrix d}
    (m : disp u D ≤ t) : Travel D (r+t) (act u X) := by
  have ht := (disp_pos _ _).trans m
  refine ⟨add_nonneg p.pos ht, fun x y => ?_⟩
  rw [price_act]
  apply (p.le _ _).trans
  apply pow_le_pow_left₀ (add_nonneg (hsNorm_nonneg _) (mul_nonneg (by norm_num) p.pos))
  have w : WeightedNear D (hsNorm ((x.val-y.val)*D)) x y := le_rfl
  have q := w.right u
  unfold WeightedNear at q
  linarith only [m,q]

theorem Travel.rotate (p : Travel D r X) {u : UnitaryMatrix d}
    (m : disp u D ≤ t) : Travel D (r+t) (rotateMap u X) := by
  have h := p.move m
  have i := p.move (u:=u⁻¹) (by rwa [disp_inv] : disp u⁻¹ D ≤ t)
  have j := p.mono (le_add_of_nonneg_right ((disp_pos _ _).trans m))
  refine ⟨h.pos, fun x y => ?_⟩
  rw [rotate_eq, map_smul, smul_eq_mul, map_add, map_add]
  linarith only [h.le x y,i.le x y,j.le x y]

theorem Travel.average [NeZero h] (p : Travel D r X) {U : Fin h → UnitaryMatrix d}
    (m : ∀ i, disp (U i) D ≤ t) : Travel D (r+t) (matrixLazyMarkov U X) := by
  have ht := (disp_pos _ _).trans (m 0)
  refine ⟨add_nonneg p.pos ht, fun x y => ?_⟩
  let b := (hsNorm ((x.val-y.val)*D) + 2*(r+t))^2
  have w : price x y X ≤ b := (p.mono (le_add_of_nonneg_right ht)).le x y
  have v : ∑ i, (price x y (act (U i) X) + price x y (act (U i)⁻¹ X)) ≤
      (h:ℝ)*(2*b) := by
    calc
      _ ≤ ∑ _ : Fin h, (2*b) := by
        apply Finset.sum_le_sum
        intro i _
        rw [two_mul]
        exact add_le_add ((p.move (m i)).le x y)
          ((p.move (u:=(U i)⁻¹) (by rw [disp_inv]; exact m i)).le x y)
      _ = _ := by simp
  simp only [matrixLazyMarkov_apply, Complex.coe_smul, map_add, map_sum,
    map_smul, smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 1/2))
    (mul_le_mul_of_nonneg_left v (lazyMarkovWeight_nonneg _))).trans_eq ?_
  rw [← mul_assoc (lazyMarkovWeight h), lazyMarkovWeight_mul_card]
  change 1/2 * b + _ = b
  ring

theorem Travel.path [NeZero h] (p : Travel D r X) {U : Fin h → UnitaryMatrix d}
    (m : ∀ i, disp (U i) D ≤ t) (n : ℕ) :
    Travel D (r+n*t) (heat U n X) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero, heat, pow_zero,
      Module.End.one_apply] using p
  | succ n ih =>
    rw [heat, pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact ih.average m

#print axioms Travel.path
#print axioms Travel.rotate
end MIPStar.Connes.Weighted
