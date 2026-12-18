module

public import Connes.CrownPowers
public import Connes.GyzInterface

@[expose] public section
/-! Matrix calculus for the displacement and averaging arguments of FINITE2 §2.
We compare with the normalized Hilbert-space convention in the GYZ supplement. -/
namespace MIPStar.Connes.Crown

open ConnesSeven ThomGame.Analysis Grid ConnesRound Microstate Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

/-- Real trace pairing on one matrix space. -/
def metric (d : ℕ) : Form (CMatrix d) where
  dot X Y := tr (Xᴴ * Y)
  flip X Y := by rw [← tr_adj (Xᴴ * Y), conjTranspose_mul, conjTranspose_conjTranspose]
  add X Y Z := by rw [conjTranspose_add, add_mul, tr_add]
  scale a X Y := by rw [conjTranspose_smul, star_trivial, smul_mul_assoc, tr_smul]
  pos X := q_pos X

theorem metric_self (X : CMatrix d) : (metric d).dot X X = hsNorm X ^ 2 := (hs_sq X).symm

theorem metric_complex (X Y : CMatrix d) :
    (metric d).dot X Y = (normalizedTrace (star X * Y)).re := by
  rw [normalizedTrace_re]
  change tr (Xᴴ * Y) = _
  rw [tr, Fintype.card_fin]
  rfl

theorem dot_cs [NeZero d] (X Y : CMatrix d) :
    (metric d).dot X Y ≤ hsNorm X * hsNorm Y := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (finiteMatrixHilbertEquiv d X) (finiteMatrixHilbertEquiv d Y)
  rw [finiteMatrixHilbert_inner, finiteMatrixHilbert_norm, finiteMatrixHilbert_norm] at h
  rw [metric_complex]
  exact (Complex.re_le_norm _).trans h

theorem hs_scale (r : ℝ) (X : CMatrix d) :
    hsNorm (r • X) = |r| * hsNorm X := by
  rw [← Complex.coe_smul, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem hs_sum {I : Type*} (s : Finset I) (f : I → CMatrix d) :
    hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s e ih =>
    rw [sum_insert e, sum_insert e]
    exact (hsNorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem hs_avg (f : F → CMatrix d) :
    hsNorm (avg f) ≤ avg (fun i => hsNorm (f i)) := by
  rw [avg, Grid.avg_eq, hs_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1/19)]
  exact mul_le_mul_of_nonneg_left (hs_sum _ _) (by norm_num)

theorem hs_avg_le {f : F → CMatrix d} {r : ℝ} (u : ∀ i, hsNorm (f i) ≤ r) :
    hsNorm (avg f) ≤ r := (hs_avg f).trans (avg_le u)

theorem hs_avg_sub {f g : F → CMatrix d} {r : ℝ}
    (u : ∀ i, hsNorm (f i - g i) ≤ r) : hsNorm (avg f - avg g) ≤ r := by
  rw [← avg_sub]; exact hs_avg_le u

/-- Matrix conjugation as a linear isometry for hsNorm. -/
abbrev act (x : UnitaryMatrix d) := matrixUnitaryConjugation x

theorem act_mul (x y : UnitaryMatrix d) (X : CMatrix d) :
    act (x*y) X = act x (act y X) := by
  change x.val*y.val*X*star (x.val*y.val) = x.val*(y.val*X*star y.val)*star x.val
  simp only [StarMul.star_mul, mul_assoc]

theorem act_adj (x : UnitaryMatrix d) (X Y : CMatrix d) :
    (metric d).dot (act x X) Y = (metric d).dot X (act x⁻¹ Y) := by
  rw [metric_complex, metric_complex, act, act, matrixUnitaryConjugation_pairing]

theorem act_dot (x : UnitaryMatrix d) (X Y : CMatrix d) :
    (metric d).dot (act x X) (act x Y) = (metric d).dot X Y := by
  rw [act_adj, act, act, matrixUnitaryConjugation_inv]

theorem act_norm (x : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (act x X) = hsNorm X := matrixUnitaryConjugation_hsNorm _ _

theorem act_op (x : UnitaryMatrix d) (X : CMatrix d) :
    matrixOpNorm (act x X) = matrixOpNorm X := matrixUnitaryConjugation_matrixOpNorm _ _

theorem act_scale (x : UnitaryMatrix d) (a : ℝ) (X : CMatrix d) :
    act x (a • X) = a • act x X := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

theorem act_avg (x : UnitaryMatrix d) (f : F → CMatrix d) :
    act x (avg f) = avg (fun n => act x (f n)) := by
  rw [avg, avg, act_scale, map_sum]

/-- Operator error transport, uniformly on the operator unit ball. -/
theorem Near.action (h : Near δ x y) {X : CMatrix d} (hX : matrixOpNorm X ≤ 1) :
    hsNorm (Crown.act x X - Crown.act y X) ≤ 2*δ := by
  change hsNorm (x.val * X * (x⁻¹).val - y.val * X * (y⁻¹).val) ≤ _
  apply (triangle _ (x.val * X * (y⁻¹).val) _).trans
  rw [← mul_sub, mul_assoc, hsNorm_unitary_mul, ← sub_mul, ← sub_mul,
    hsNorm_mul_unitary, two_mul]
  apply add_le_add
  · exact (hsNorm_mul_le_left _ _).trans (by
      exact (mul_le_mul hX (show hsNorm ((x⁻¹).val - (y⁻¹).val) ≤ δ from h.inv)
        (hsNorm_nonneg _) zero_le_one).trans_eq (one_mul _))
  · exact (hsNorm_mul_le_right _ _).trans (by
      exact (mul_le_mul (show hsNorm (x.val-y.val) ≤ δ from h) hX
        (matrixOpNorm_nonneg _) h.pos).trans_eq (mul_one _))

/-- Displacement by a unitary, equal to the additive commutator norm. -/
def disp (x : UnitaryMatrix d) (X : CMatrix d) := hsNorm (act x X - X)

theorem disp_eq (x : UnitaryMatrix d) (X : CMatrix d) :
    disp x X = hsNorm (x.val*X-X*x.val) := matrixUnitaryConjugation_sub_hsNorm x X

theorem disp_pos (x : UnitaryMatrix d) (X : CMatrix d) : 0 ≤ disp x X :=
  hsNorm_nonneg _

theorem disp_mul (x y : UnitaryMatrix d) (X : CMatrix d) :
    disp (x*y) X ≤ disp x X + disp y X := by
  unfold disp
  rw [act_mul, add_comm]
  apply (triangle _ (act x X) _).trans
  rw [← map_sub, act_norm]

theorem disp_inv (x : UnitaryMatrix d) (X : CMatrix d) : disp x⁻¹ X = disp x X := by
  unfold disp
  rw [← act_norm x⁻¹ (act x X - X), map_sub]
  have h : act x⁻¹ (act x X) = X := matrixUnitaryConjugation_inv _ _
  rw [h, hsNorm_sub_comm]

theorem disp_pow (x : UnitaryMatrix d) (n : ℕ) (X : CMatrix d) :
    disp (x^n) X ≤ n * disp x X := by
  induction n with
  | zero =>
    rw [pow_zero, disp_eq]
    change hsNorm (1 * X - X * 1) ≤ _
    simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (disp_mul _ _ _).trans (add_le_add ih le_rfl)

theorem disp_ck (x y : UnitaryMatrix d) (X : CMatrix d) :
    disp (ck x y) X ≤ 2*(disp x X + disp y X) := by
  rw [ck]
  apply (disp_mul _ _ _).trans
  rw [disp_inv, two_mul]
  exact add_le_add (disp_mul _ _ _) ((disp_mul y x _).trans_eq (add_comm _ _))

theorem disp_ad (x y : UnitaryMatrix d) (X : CMatrix d) :
    disp y (act x⁻¹ X) = disp (ad x y) X := by
  unfold disp
  have g : act x (act x⁻¹ X) = X := by
    simpa only [inv_inv] using matrixUnitaryConjugation_inv x⁻¹ X
  rw [← act_norm x (act y _ - _), map_sub, ad, act_mul, act_mul, g]

theorem Near.disp (h : Near δ x y) {X : CMatrix d} (hX : matrixOpNorm X ≤ 1) :
    Crown.disp x X ≤ Crown.disp y X + 2*δ := by
  unfold Crown.disp
  rw [add_comm]
  exact (triangle _ (Crown.act y X) _).trans (add_le_add (h.action hX) le_rfl)

#print axioms dot_cs
#print axioms Near.action
#print axioms disp_ad

end
end MIPStar.Connes.Crown
