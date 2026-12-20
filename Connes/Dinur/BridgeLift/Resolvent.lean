import Connes.Dinur.BridgeLift.Spectral

/-! The change-of-vector bound in a fixed quadrature block. The left contraction
depends on the moving effect. The right resolvent stays fixed when averaging. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeLift
open MIPStar.Connes.Dinur.Bridge
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A X : Op ι}

lemma res_mul (h : 0 ≤ A) (p : ℝ) : res h p * A = block h p := by
  have hs := block_star h p
  rw [block, conjTranspose_mul, res_star, h.posSemidef.isHermitian.eq] at hs
  exact hs

/-- Two different effects need not commute. -/
lemma block_difference (hx : 0 ≤ X) (ha : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    block hx p - block ha p = (p • res hx p) * (X - A) * res ha p := by
  calc
    _ = res hx p * (X * den A p - den X p * A) * res ha p := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (res hx p) X,
        ← Matrix.mul_assoc (res hx p) (den X p), Matrix.mul_assoc (res hx p * X),
        den_res ha hp, res_den hx hp, Matrix.mul_one, Matrix.one_mul, res_mul]
      rfl
    _ = _ := by
      simp only [den, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, add_sub_add_left_eq_sub, ← smul_sub]

lemma gram_contraction {R : Op ι} (hr : gram R ≤ 1) (C : Op ι) :
    gram (R * C) ≤ gram C := by
  simpa only [gram, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc, Matrix.one_mul]
    using star_left_conjugate_le_conjugate hr C

lemma block_bound (hx : 0 ≤ X) (ha : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    gram (block hx p - block ha p) ≤ res ha p * ((X - A) * (X - A)) * res ha p := by
  rw [block_difference hx ha hp, Matrix.mul_assoc]
  refine (gram_contraction (res_contract hx hp) _).trans (le_of_eq ?_)
  simp only [gram, conjTranspose_mul, res_star, conjTranspose_sub,
    hx.posSemidef.isHermitian.eq, ha.posSemidef.isHermitian.eq, Matrix.mul_assoc]

variable {T Ω : Type} [Fintype Ω] {D : T → Op ι} (pos : ∀ t, 0 ≤ D t)

lemma block_average (t : T) (u : Ω → T) (p : Ω → ℝ) (a : ℝ) (hp : ∀ o, 0 ≤ p o)
    (hv : (∑ o, p o • ((D (u o) - D t) * (D (u o) - D t))) ≤ a • (D t - D t * D t))
    {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    (∑ o, p o • gram (block (pos (u o)) q - block (pos t) q)) ≤
      a • (res (pos t) q * (D t - D t * D t) * res (pos t) q) := by
  let R := res (pos t) q
  have hs : IsSelfAdjoint R := res_star (pos t) q
  calc
    _ ≤ ∑ o, p o • (R * ((D (u o) - D t) * (D (u o) - D t)) * R) :=
      Finset.sum_le_sum fun o _ =>
        smul_le_smul_of_nonneg_left (block_bound (pos (u o)) (pos t) hq) (hp o)
    _ = R * (∑ o, p o • ((D (u o) - D t) * (D (u o) - D t))) * R := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ ≤ R * (a • (D t - D t * D t)) * R := hs.conjugate_le_conjugate hv
    _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul]

#print axioms block_difference
#print axioms block_average

end MIPStar.Connes.Dinur.BridgeLift
