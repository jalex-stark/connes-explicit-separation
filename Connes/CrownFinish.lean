module

public import Connes.CrownReverse

@[expose] public section
/-! FINITE2 §8. The cube of the lamp-normalizing rotation is approximately
central for H. The reverse estimate keeps its translate close to A. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis ConnesRound ConnesALT ConnesSeven Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {A D : StarSubalgebra ℂ (CMatrix d)} {B : Base d}
  {δ β : ℝ}

theorem disp_change (x : UnitaryMatrix d) (X Y : CMatrix d) :
    disp x X ≤ disp x Y + 2*hsNorm (X-Y) := by
  unfold disp
  apply (triangle _ (act x Y) _).trans
  rw [← map_sub, act_norm, two_mul, ← add_assoc, add_comm (hsNorm (_ - Y))]
  have m := triangle (act x Y) Y X
  rw [hsNorm_sub_comm Y X] at m
  linarith only [m]

theorem Base.Inputs.cube (g : B.Inputs δ) : B.Small B.z.val (3*δ) := by
  have k : act B.y⁻¹ B.z.val = B.z.val := by
    change (ad B.y⁻¹ B.z).val = _
    rw [show ad B.y⁻¹ B.z = B.z by unfold ad z; group]
  have a : disp B.a B.z.val ≤ δ := by
    rw [disp_eq]
    exact (Near.ck_one.mp g.za).symm
  have r : disp B.r B.z.val ≤ δ := by
    rw [disp_eq]
    exact (Near.ck_one.mp g.zr).symm
  have b : disp B.b B.z.val ≤ δ := by rw [b, ← disp_ad, k]; exact a
  have c : disp B.c B.z.val ≤ δ := by rw [c, ← disp_ad, k]; exact b
  have f (x : UnitaryMatrix d) (h : disp x B.z.val ≤ δ) :
      disp (ad x B.c) B.z.val ≤ 3*δ := by
    rw [ad]
    apply (disp_mul _ _ _).trans
    rw [disp_inv]
    linarith only [disp_mul x B.c B.z.val,h,c]
  have m := g.pos
  intro i
  fin_cases i
  · exact a.trans (by linarith)
  · exact b.trans (by linarith)
  · exact c.trans (by linarith)
  · exact f _ r
  · exact f B.r⁻¹ (by rw [disp_inv]; exact r)

/-- FINITE2 (1) from the two reconstructed algebras in this dimension. -/
theorem Base.Inputs.close_quarter [NeZero d] (g : B.Inputs δ) (t : 4096*δ ≤ tol)
    (a : Regular B.H A) (b : Regular B.G D) : Near (1/4) B.g B.l := by
  obtain ⟨X,hx,nx,ex⟩ := a.to_alg (matrixOpNorm_unitary_le _) g.cube
  obtain ⟨Y,hy,ny,ey⟩ := a.reverse b g t 6 X hx nx
  change hsNorm (act B.t X - Y) ≤ _ at ey
  have k : hsNorm (B.l.val-Y) ≤ 2*tol+2^34*tol := by
    change hsNorm (act B.t B.z.val - Y) ≤ _
    apply (triangle _ (act B.t X) _).trans
    rw [← map_sub,act_norm]
    exact add_le_add (ex.trans (by linarith only [t,g.pos])) ey
  have u : disp B.d1 Y ≤ 5*tol := a.small hy ny 3
  change disp B.d1 B.l.val ≤ _
  exact (disp_change _ _ Y).trans (by
    have z : 5*tol + 2*(2*tol+2^34*tol) ≤ 1/4 := by norm_num [tol]
    linarith only [k,u,z])

theorem Base.Inputs.close [NeZero d] (g : B.Inputs δ) (t : 4096*δ ≤ tol)
    (a : Regular B.H A) (b : Regular B.G D) : Near (1/2) B.g B.l :=
  (g.close_quarter t a b).mono (by norm_num)

/-- The remaining finite-internality input is stated for one defect scale. -/
theorem rigid_of_transfer (tr : Transfer β) (t : 4096*δ ≤ tol)
    (f : ∀ {d : ℕ} [NeZero d] {B : Base d},
      B.Inputs δ → Ready B.H β ∧ Ready B.G β) : Rigidity δ := by
  intro d _ B g
  obtain ⟨a,b⟩ := f g
  obtain ⟨A,hA⟩ := tr _ a
  obtain ⟨D,hD⟩ := tr _ b
  exact g.close t hA hD

theorem budget {n : ℕ} (h : 60 ≤ n) : 4096*tiny n ≤ tol := by
  rw [show (4096 : ℝ) = 2^12 by norm_num]
  exact tiny_mul (m := 12) (k := 48) (n := n) h

/-- The arithmetic of FINITE2 at the proposed improved scale. -/
theorem rigid_fixed (tr : Transfer (tiny 4550)) : Rigidity (tiny 19000) :=
  rigid_of_transfer tr (budget (by decide)) fun g => g.fixed

/-- A second instantiation for any smaller accuracy where a finite theorem
is available. All numerical constants here are independent of matrix size. -/
theorem rigid_generic {n : ℕ} (hn : 100 ≤ n) (tr : Transfer (tiny n)) :
    Rigidity (tiny (n*16+27)) := by
  apply rigid_of_transfer tr
  · exact budget (by omega)
  intro d _ B g
  apply g.ready (tiny_pos n)
  · exact (tiny_anti hn).trans (by norm_num [tiny])
  rw [tiny_pow]
  exact tiny_mul le_rfl

#print axioms Base.Inputs.close
#print axioms rigid_fixed
#print axioms rigid_generic

end
end MIPStar.Connes.Crown
