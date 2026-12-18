module

public import Connes.CrownFixed
public import Connes.Block.Main

@[expose] public section
/-! FINITE2 §8. The two near invariant algebras need not be nested. First
edit the inverse generators to commute with the second one exactly. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d h : ℕ} {U : Fin h → UnitaryMatrix d}
  {A D : StarSubalgebra ℂ (CMatrix d)} {B : Base d} {X : CMatrix d} {s : ℝ}

theorem tol_pos : 0 < tol := by norm_num [tol]

theorem hs_le_iff : hsNorm X ≤ s ↔ q X ≤ s^2 ∧ 0 ≤ s := by
  rw [← hs_sq]
  exact ⟨fun h => ⟨pow_le_pow_left₀ (hsNorm_nonneg _) h _, (hsNorm_nonneg _).trans h⟩,
    fun h => (sq_le_sq₀ (hsNorm_nonneg _) h.2).mp h.1⟩

theorem sq_comm (x : UnitaryMatrix d) (Y : CMatrix d) :
    q (bracket x.val Y) = disp x Y ^ 2 := by rw [disp_eq, hs_sq, bracket]

theorem Regular.single [NeZero h] (a : Regular U A) (hx : X ∈ A)
    (hn : matrixOpNorm X ≤ 1) (i : Fin h) (k : ℝ) (hk : 0 ≤ k)
    (hw : 4 * (h : ℝ) ≤ k^2) : disp (U i) X ≤ k*tol := by
  apply (sq_le_sq₀ (disp_pos _ _) (mul_nonneg hk tol_pos.le)).mp
  rw [mul_pow]
  exact (cost_single U X i).trans
    (mul_le_mul hw (Real.sqrt_le_iff.mp (a.energy _ hx hn)).2 (cost_pos _ _) (sq_nonneg _))

theorem Regular.to_alg [NeZero h] (a : Regular U A) (hn : matrixOpNorm X ≤ 1)
    (ha : ∀ i, disp (U i) X ≤ s) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm (X-Y) ≤ 1024*s + tol := by
  obtain ⟨Y,hY,g,k⟩ := a.distance _ hn
  exact ⟨Y,hY,g,by linarith only [k,cost_sup U X ha]⟩

theorem Regular.small (a : Regular B.H A) (hx : X ∈ A) (hn : matrixOpNorm X ≤ 1) :
    B.Small X (5*tol) :=
  fun i => a.single hx hn i 5 (by norm_num) (by norm_num)

theorem Regular.low (b : Regular B.G D) (hx : X ∈ D) (hn : matrixOpNorm X ≤ 1)
    (i : Fin 9) : disp (B.G i) X ≤ 6*tol :=
  b.single hx hn i 6 (by norm_num) (by norm_num)

theorem Regular.nested (a : Regular B.H A) (b : Regular B.G D)
    (v : UnitaryMatrix d) (hv : v.val ∈ D) : ∃ X ∈ A, q (v.val-X) ≤ (2^13*tol)^2 := by
  have g := matrixOpNorm_unitary_le v
  have k := b.low hv g
  have t : B.Small v.val (6*tol) := by
    intro i
    fin_cases i
    · exact k 0
    · exact k 1
    · exact k 2
    · exact k 3
    · exact k 4
  obtain ⟨Y,hY,_,m⟩ := a.to_alg g t
  exact ⟨Y,hY,(hs_le_iff.mp (m.trans (by linarith only [tol_pos] :
    1024*(6*tol)+tol ≤ 2^13*tol))).1⟩

/-- FINITE2 §8, first edit. The same constants work for every generator. -/
theorem Regular.edit [NeZero d] (b : Regular B.G D) :
    ∃ V : Fin 9 → UnitaryMatrix d, (∀ i, ∀ Z ∈ D, (V i).val*Z = Z*(V i).val) ∧
      ∀ i, Near (12*tol) (B.G i)⁻¹ (V i) := by
  have h (i : Fin 9) := Block.correct D (B.G i)⁻¹ (e := 6*tol)
    (mul_nonneg (by norm_num) tol_pos.le) (by
      intro v hv
      rw [sq_comm, disp_inv]
      exact pow_le_pow_left₀ (disp_pos _ _) (b.low hv (matrixOpNorm_unitary_le _) i) 2)
  choose V p m using h
  refine ⟨V,p,fun i => ?_⟩
  rw [show (12:ℝ)*tol = 2*(6*tol) by ring]
  exact Near.of_sq (by linarith only [tol_pos]) (m i)

#print axioms Regular.nested
#print axioms Regular.edit

end
end MIPStar.Connes.Crown
