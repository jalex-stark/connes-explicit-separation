module

public import Connes.FiveSharp.Final

@[expose] public section
/-! Mean-square form of FiveSharp's transport inequalities. The
permitted error varies with each point on the Heisenberg grid. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Crown.Grid FiveSharp Finset
noncomputable section
variable {d : ℕ} {a b e t : ℝ}

def Linked (t a b : ℝ) : Prop :=
  a ≤ factor*b + 4097*t ∧ b ≤ factor*a + 4097*t

theorem of_link (h : Link e a b) (u : e^2 ≤ t) : Linked t a b :=
  ⟨by linarith only [h.1,u],by linarith only [h.2,u]⟩

theorem Linked.toLink (h : Linked t a b) (u : t ≤ e^2) : Link e a b :=
  ⟨by linarith only [h.1,u],by linarith only [h.2,u]⟩

theorem linked_avg {f g u : F → ℝ} (h : ∀ i, Linked (u i) (f i) (g i)) :
    Linked (avg u) (avg f) (avg g) := by
  have hl := avg_mono (f:=f) (g:=fun i => factor*g i + 4097*u i) fun i => (h i).1
  have hr := avg_mono (f:=g) (g:=fun i => factor*f i + 4097*u i) fun i => (h i).2
  simp only [avg_add,avg_mul] at hl hr
  exact ⟨hl,hr⟩

def cube (u : Array19 ℝ) : ℝ := avg fun i => avg fun j => avg (u i j)

theorem cube_scale (r : ℝ) (u : Array19 ℝ) :
    cube (fun i j k => r*u i j k) = r*cube u := by
  simp only [cube,avg_mul]

theorem linked_cube {f g : Array19 (CMatrix d)} {u : Array19 ℝ}
    (h : ∀ i j k, Linked (u i j k) a ((metric d).dot (f i j k) (g i j k))) :
    Linked (cube u) a ((dot3 (metric d)).dot f g) := by
  have w (i j : F) := linked_avg (f:=fun _ => a)
    (g:=fun k => (metric d).dot (f i j k) (g i j k)) (h i j)
  have v (i : F) := linked_avg (f:=fun _ => avg (fun _ => a))
    (g:=fun j => avg fun k => (metric d).dot (f i j k) (g i j k)) (w i)
  have s := linked_avg (f:=fun _ => avg fun _ => avg fun _ => a)
    (g:=fun i => avg fun j => avg fun k => (metric d).dot (f i j k) (g i j k)) v
  simpa only [avg_const] using! s

theorem link_lift_cube (x y : UnitaryMatrix d) {X : CMatrix d} {R : Array19 (CMatrix d)}
    {u : Array19 ℝ} {q : Array19 ℝ}
    (h : ∀ i j k, hsNorm (lift19 x y X i j k - R i j k) ≤ q i j k)
    (hq : ∀ i j k, (q i j k)^2 ≤ u i j k)
    (hu : cube u ≤ e^2) :
    Link e ((metric d).dot X X) ((dot3 (metric d)).dot R R) := by
  apply Linked.toLink _ hu
  apply linked_cube
  intro i j k
  simpa only [lift19,act_dot] using of_link (link_sq (h i j k)) (hq i j k)

theorem mean_pos {u : F → ℝ} (h : ∀ i, 0 ≤ u i) : 0 ≤ avg u := by
  rw [Crown.Grid.avg_eq]
  exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => h i)

theorem mean_root {u : F → ℝ} (h : ∀ i, 0 ≤ u i) :
    avg (fun i => Real.sqrt (u i)) ≤ Real.sqrt (avg u) := by
  have v := sum_mul_sq_le_sq_mul_sq univ (fun _ : F => (1:ℝ)) (fun i => Real.sqrt (u i))
  simp only [one_mul,one_pow,Real.sq_sqrt (h _),sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one,Nat.cast_ofNat] at v
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mean_pos h),Crown.Grid.avg_eq,Crown.Grid.avg_eq,mul_pow]
  linarith only [v]

theorem hs_mean_root {u : F → ℝ} {f g : F → CMatrix d} (h : ∀ i, 0 ≤ u i)
    (w : ∀ i, hsNorm (f i - g i) ≤ Real.sqrt (u i)) :
    hsNorm (avg f-avg g) ≤ Real.sqrt (avg u) := by
  rw [← avg_sub]
  exact (hs_avg _).trans ((avg_mono w).trans (mean_root h))

#print axioms linked_cube
#print axioms hs_mean_root
end
end MIPStar.Connes.Accel
