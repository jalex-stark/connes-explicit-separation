module

public import Connes.CrownEdit

@[expose] public section
/-! FINITE2 §8. Apply the finite two-algebra inequality of NORMALIZATION (8)
to recover the missing orientation of the shear. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {A D : StarSubalgebra ℂ (CMatrix d)} {B : Base d}
  {V : Fin 9 → UnitaryMatrix d} {δ : ℝ}

theorem Regular.forward (a : Regular B.H A) (g : B.Inputs δ) (t : 4096*δ ≤ tol)
    (e : ∀ i, Near (12*tol) (B.G i)⁻¹ (V i)) (i : Fin 9)
    (X : CMatrix d) (hx : X ∈ A) (hn : matrixOpNorm X ≤ 1) :
    ∃ Y ∈ A, q (act (V i) X - Y) ≤ (2^17*tol)^2 := by
  obtain ⟨Y,hY,_,m⟩ := a.to_alg ((act_op _ _).le.trans hn)
    ((a.small hx hn).propagate g hn i)
  have k := (triangle _ _ Y).trans (add_le_add ((e i).symm.action hn) m)
  refine ⟨Y,hY,(hs_le_iff.mp (k.trans ?_)).1⟩
  linarith only [t,tol_pos]

theorem Regular.test (b : Regular B.G D) (e : ∀ i, Near (12*tol) (B.G i)⁻¹ (V i))
    (X : CMatrix d) (hn : matrixOpNorm X ≤ 1)
    (h : ∀ i, q (bracket (V i).val X) ≤ (4*(2^17*tol+2*(2^13*tol)))^2) :
    ∃ Y ∈ D, q (X-Y) ≤ (2^31*tol)^2 := by
  have k (i : Fin 9) : disp (B.G i) X ≤ 4*(2^17*tol+2*(2^13*tol))+24*tol := by
    have a := h i
    rw [sq_comm] at a
    have u := (sq_le_sq₀ (disp_pos _ _) (by linarith only [tol_pos] :
      0 ≤ 4*(2^17*tol+2*(2^13*tol)))).mp a
    rw [← disp_inv]
    linarith only [u,(e i).disp hn]
  obtain ⟨Y,hY,_,m⟩ := b.to_alg hn k
  exact ⟨Y,hY,(hs_le_iff.mp (m.trans (by linarith only [tol_pos]))).1⟩

theorem act_inv (x : UnitaryMatrix d) (X : CMatrix d) :
    act x⁻¹ X = x.valᴴ * X * x.val := by
  simp only [act, matrixUnitaryConjugation_apply, UnitaryGroup.inv_val, star_star]
  rfl

/-- The reverse estimate for all nine generators, with the original coordinates. -/
theorem Regular.reverse [NeZero d] (a : Regular B.H A) (b : Regular B.G D)
    (g : B.Inputs δ) (t : 4096*δ ≤ tol) (i : Fin 9)
    (X : CMatrix d) (hx : X ∈ A) (hn : matrixOpNorm X ≤ 1) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm (act (B.G i) X-Y) ≤ 2^34*tol := by
  obtain ⟨V,p,e⟩ := b.edit
  have z := tol_pos
  obtain ⟨Y,hY,hy,k⟩ := Block.normalize A D V
    (r := 2^17*tol) (η := 2^13*tol) (γ := 2^31*tol)
    (by positivity) (by positivity) (by positivity) p (a.forward g t e)
    (a.nested b) (b.test e) i X hx hn
  have l := hs_le_iff.mpr ⟨k,by positivity⟩
  have u := (e i).inv.action hn
  rw [inv_inv] at u
  rw [← act_inv (V i) X] at l
  refine ⟨Y,hY,hy,(triangle _ _ Y).trans ((add_le_add u l).trans ?_)⟩
  linarith only [z]

#print axioms Regular.forward
#print axioms Regular.test
#print axioms Regular.reverse

end
end MIPStar.Connes.Crown
