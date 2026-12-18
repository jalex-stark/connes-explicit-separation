module

public import Connes.HeatSeries

@[expose] public section
/-! HEAT §3. Use a single Euclidean bound for the five displacements.
Allow one exceptional coordinate and a small additive error per coordinate. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown Crown.Grid Finset Weighted
noncomputable section
variable {d : ℕ} {L : Fin 5 → UnitaryMatrix d} {Y Z : CMatrix d} {δ : ℝ}

def speed (L : Fin 5 → UnitaryMatrix d) (Y : CMatrix d) := Real.sqrt (totalFive L Y)

theorem speed_pos (L : Fin 5 → UnitaryMatrix d) (Y : CMatrix d) : 0 ≤ speed L Y :=
  Real.sqrt_nonneg _

theorem speed_sq (L : Fin 5 → UnitaryMatrix d) (Y : CMatrix d) :
    speed L Y^2 = totalFive L Y := by
  unfold speed
  apply Real.sq_sqrt
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem one_le (L : Fin 5 → UnitaryMatrix d) (Y : CMatrix d) (i : Fin 5) :
    disp (L i) Y ≤ speed L Y := by
  apply (sq_le_sq₀ (disp_pos _ _) (speed_pos _ _)).mp
  rw [speed_sq]
  exact single_le_sum (f:=fun j => disp (L j) Y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem charge (e : Equiv.Perm (Fin 5)) (hδ : 0 ≤ δ)
    (w : Fin 5 → ℝ)
    (hw : ∀ i, disp (L i) Z ^ 2 ≤ (disp (L (e i)) Y + δ)^2 + w i) :
    totalFive L Z ≤ totalFive L Y + 5*(2*speed L Y*δ+δ^2) + ∑ i, w i := by
  have pt (i : Fin 5) : disp (L i) Z ^ 2 ≤
      disp (L (e i)) Y ^ 2 + (2*speed L Y*δ+δ^2) + w i := by
    linarith only [hw i,mul_le_mul_of_nonneg_right (one_le L Y (e i)) hδ]
  have t := sum_le_sum (s:=univ) (fun i _ => pt i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,Equiv.sum_comp e (fun i => disp (L i) Y ^ 2)] at t
  exact t

theorem isometry (e : Equiv.Perm (Fin 5)) (hδ : 0 ≤ δ)
    (h : ∀ i, disp (L i) Z ≤ disp (L (e i)) Y + 4*δ) :
    speed L Z ≤ speed L Y + 20*δ := by
  have a := charge (L:=L) (Y:=Y) (Z:=Z) e (δ:=4*δ) (by positivity)
    (fun _ => 0) (fun i => (pow_le_pow_left₀ (disp_pos _ _) (h i) 2).trans_eq (add_zero _).symm)
  rw [sum_const_zero] at a
  apply (sq_le_sq₀ (speed_pos _ _) (add_nonneg (speed_pos _ _) (by positivity))).mp
  linarith only [a,speed_sq L Y,speed_sq L Z,sq_nonneg δ]

theorem exception (hδ : 0 ≤ δ) (k : Fin 5)
    (s : disp (L k) Z ≤ 8*speed L Y + 2*δ)
    (h : ∀ i, i ≠ k → disp (L i) Z ≤ disp (L i) Y + 2*δ) :
    speed L Z ≤ 9*speed L Y + 5*δ := by
  have hp := speed_pos L Y
  have a := charge (L:=L) (Y:=Y) (Z:=Z) (Equiv.refl _) (δ:=2*δ) (by positivity)
    (fun i => if i = k then (8*speed L Y + 2*δ)^2 else 0) (by
      intro i
      dsimp only
      by_cases b : i = k
      · subst i
        rw [ite_eq_left rfl]
        exact (pow_le_pow_left₀ (disp_pos _ _) s 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      rw [ite_eq_right b,add_zero]
      exact pow_le_pow_left₀ (disp_pos _ _) (h i b) 2)
  simp only [sum_ite_eq',mem_univ,ite_true] at a
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  linarith only [a,speed_sq L Y,speed_sq L Z,sq_nonneg δ,sq_nonneg (speed L Y),mul_nonneg hp hδ]

#print axioms isometry
#print axioms exception
end
end MIPStar.Connes.Heat
