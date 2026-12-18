module

public import Connes.Ease.Interface
public import Connes.CrownFinish

@[expose] public section
/-! FINITE2 §8 with separate distance and energy tolerances. The same
normalization argument handles both the four and six independent unitaries. -/
namespace MIPStar.Connes.Ease

open Crown ThomGame.Analysis ConnesALT ConnesRound ConnesSeven Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

/-- Cost of forward near-inclusion after editing the inverse generators. -/
def forwardTol := (1024*81 + 24) * energyTol + distanceTol

/-- Cost of including the approximate commutant of G in that of H. -/
def nestedTol := 6144 * energyTol + distanceTol

/-- Cost of the commutant test in the two-algebra inequality. -/
def testTol := 1024 * (4*(forwardTol + 2*nestedTol) + 24*energyTol) + distanceTol

/-- Cost of the return inclusion after undoing the edit. -/
def reverseTol :=
  24*(forwardTol + 2*nestedTol) + 4*testTol + 4*nestedTol + 24*energyTol

theorem forward_pos : 0 < forwardTol := by
  unfold forwardTol
  have := energy_pos
  have := distance_pos
  positivity

theorem nested_pos : 0 < nestedTol := by
  unfold nestedTol
  linarith only [energy_pos,distance_pos]

theorem test_pos : 0 < testTol := by
  unfold testTol
  linarith only [energy_pos,distance_pos,forward_pos,nested_pos]

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d}
    {H : Fin 5 → UnitaryMatrix d} {G V : Fin 9 → UnitaryMatrix d}
    {A D : StarSubalgebra ℂ (CMatrix d)} {X : CMatrix d} {s : ℝ}

/-- Only the reverse action on small displacements uses the compressor relations. -/
structure Control (H : Fin 5 → UnitaryMatrix d) (G : Fin 9 → UnitaryMatrix d) : Prop where
  included : ∀ i, H i ∈ Set.range G
  push : ∀ X, matrixOpNorm X ≤ 1 → (∀ i, disp (H i) X ≤ 5*energyTol) →
    ∀ j i, disp (H i) (act (G j)⁻¹ X) ≤ 81*energyTol

theorem Regular.single [NeZero h] (a : Regular U A) (hx : X ∈ A)
    (hn : matrixOpNorm X ≤ 1) (i : Fin h) (k : ℝ) (hk : 0 ≤ k)
    (hw : 4 * (h : ℝ) ≤ k^2) : disp (U i) X ≤ k*energyTol := by
  apply (sq_le_sq₀ (disp_pos _ _) (mul_nonneg hk energy_pos.le)).mp
  rw [mul_pow]
  exact (cost_single U X i).trans
    (mul_le_mul hw (Real.sqrt_le_iff.mp (a.energy _ hx hn)).2 (cost_pos _ _) (sq_nonneg _))

theorem Regular.to_alg [NeZero h] (a : Regular U A) (hn : matrixOpNorm X ≤ 1)
    (ha : ∀ i, disp (U i) X ≤ s) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm (X-Y) ≤ 1024*s + distanceTol := by
  obtain ⟨Y,hY,g,k⟩ := a.distance _ hn
  exact ⟨Y,hY,g,by linarith only [k,cost_sup U X ha]⟩

theorem Regular.low (v : Regular G D) (hx : X ∈ D) (hn : matrixOpNorm X ≤ 1)
    (j : Fin 9) : disp (G j) X ≤ 6*energyTol :=
  v.single hx hn j 6 (by norm_num) (by norm_num)

theorem Regular.edit [NeZero d] (v : Regular G D) :
    ∃ V : Fin 9 → UnitaryMatrix d, (∀ j, ∀ Z ∈ D, (V j).val*Z = Z*(V j).val) ∧
      ∀ j, Near (12*energyTol) (G j)⁻¹ (V j) := by
  have f (j) := Block.correct D (G j)⁻¹ (e := 6*energyTol)
    (mul_nonneg (by norm_num) energy_pos.le) (by
      intro x hx
      rw [sq_comm,disp_inv]
      exact pow_le_pow_left₀ (disp_pos _ _) (v.low hx (matrixOpNorm_unitary_le _) j) _)
  choose V hz hm using f
  rw [show (12:ℝ)*energyTol = 2*(6*energyTol) by ring]
  exact ⟨V,hz,fun j => Near.of_sq (by linarith only [energy_pos]) (hm j)⟩

theorem Regular.test (v : Regular G D) (e : ∀ j, Near (12*energyTol) (G j)⁻¹ (V j))
    (X : CMatrix d) (hn : matrixOpNorm X ≤ 1)
    (hw : ∀ j, q (bracket (V j).val X) ≤ (4*(forwardTol + 2*nestedTol))^2) :
    ∃ Y ∈ D, q (X-Y) ≤ testTol^2 := by
  have hd (j) : disp (G j) X ≤ 4*(forwardTol + 2*nestedTol) + 24*energyTol := by
    have t := hw j
    rw [sq_comm] at t
    have r := (sq_le_sq₀ (disp_pos _ _) (by linarith only [forward_pos,nested_pos] :
      0 ≤ 4*(forwardTol + 2*nestedTol))).mp t
    rw [← disp_inv]
    linarith only [r,(e j).disp hn]
  obtain ⟨Y,hY,_,m⟩ := v.to_alg hn hd
  exact ⟨Y,hY,(hs_le_iff.mp m).1⟩

namespace Control

variable (c : Control H G)
include c

theorem nested (u : Regular H A) (v : Regular G D)
    (x : UnitaryMatrix d) (hx : x.val ∈ D) :
    ∃ y ∈ A, q (x.val-y) ≤ nestedTol^2 := by
  have hn := matrixOpNorm_unitary_le x
  have he (i) : disp (H i) x.val ≤ 6*energyTol := by
    obtain ⟨j,hj⟩ := c.included i
    rw [← hj]
    exact v.low hx hn j
  obtain ⟨y,hy,_,hm⟩ := u.to_alg hn he
  refine ⟨y,hy,(hs_le_iff.mp (hm.trans ?_)).1⟩
  unfold nestedTol
  linarith

theorem forward (u : Regular H A) (e : ∀ j, Near (12*energyTol) (G j)⁻¹ (V j))
    (j : Fin 9) (X : CMatrix d) (hx : X ∈ A) (hn : matrixOpNorm X ≤ 1) :
    ∃ Y ∈ A, q (act (V j) X - Y) ≤ forwardTol^2 := by
  have he := c.push X hn (fun i => u.single hx hn i 5 (by norm_num) (by norm_num)) j
  obtain ⟨Y,hY,_,m⟩ := u.to_alg ((act_op _ _).le.trans hn) he
  have l := (triangle _ _ Y).trans (add_le_add ((e j).symm.action hn) m)
  refine ⟨Y,hY,(hs_le_iff.mp (l.trans ?_)).1⟩
  unfold forwardTol
  linarith

/-- Reverse the near-inclusion using the finite two-algebra inequality. -/
theorem reverse [NeZero d] (u : Regular H A) (v : Regular G D) (j : Fin 9)
    (X : CMatrix d) (hx : X ∈ A) (hn : matrixOpNorm X ≤ 1) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm (act (G j) X-Y) ≤ reverseTol := by
  obtain ⟨V,hV,e⟩ := v.edit
  obtain ⟨Y,hY,hy,m⟩ := Block.normalize A D V
    forward_pos.le nested_pos.le test_pos.le hV (c.forward u e) (c.nested u v)
    (v.test e) j X hx hn
  have l := hs_le_iff.mpr ⟨m,by linarith only [forward_pos,nested_pos,test_pos]⟩
  have t := (e j).inv.action hn
  rw [inv_inv] at t
  rw [← act_inv (V j) X] at l
  refine ⟨Y,hY,hy,(triangle _ _ Y).trans ((add_le_add t l).trans ?_)⟩
  unfold reverseTol
  linarith

omit c in
theorem budget {η : ℝ} (hη : η ≤ tiny 15) :
    5*energyTol + 2*(1024*(3*η)+distanceTol + reverseTol) ≤ 1/3 := by
  norm_num [tiny,energyTol,distanceTol,reverseTol,testTol,forwardTol,nestedTol] at hη ⊢
  linarith only [hη]

/-- After moving to the padded dimension, each translated approximate
centralizer unitary has all H-displacements at most one third. -/
theorem marked [NeZero d] (u : Regular H A) (v : Regular G D) (z : UnitaryMatrix d)
    {η : ℝ} (hz : ∀ i, disp (H i) z.val ≤ 3*η) (hη : η ≤ tiny 15)
    (i : Fin 5) (j : Fin 9) :
    Near (1/3) (ad (H i) (ad (G j) z)) (ad (G j) z) := by
  obtain ⟨X,hx,nx,ex⟩ := u.to_alg (matrixOpNorm_unitary_le _) hz
  obtain ⟨Y,hy,ny,ey⟩ := c.reverse u v j X hx nx
  have l : hsNorm ((ad (G j) z).val-Y) ≤ 1024*(3*η) + distanceTol + reverseTol := by
    change hsNorm (act (G j) z.val - Y) ≤ _
    apply (triangle _ (act (G j) X) _).trans
    rw [← map_sub, act_norm]
    exact add_le_add ex ey
  have e := u.single hy ny i 5 (by norm_num) (by norm_num)
  change disp (H i) (ad (G j) z).val ≤ _
  exact (disp_change _ _ Y).trans (by linarith only [l,e,budget hη])

#print axioms reverse
#print axioms budget
#print axioms marked

end Control
end
end MIPStar.Connes.Ease
