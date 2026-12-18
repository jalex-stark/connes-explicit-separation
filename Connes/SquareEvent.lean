module

public import Connes.SquareMeasure

@[expose] public section
/-! SQUARES §3, including partial comparisons. We allocate 32 times the
largest forbidden-event amplitude at a given question pair. This simple
triangle-inequality budget permits arbitrary weights later on. -/
namespace MIPStar.Connes.Square

open ThomGame.Analysis Matrix Finset
noncomputable section

variable {d k : ℕ} {ε : ℝ} {p : Obs d} {q : Obs k} {X : Rect d k}

theorem by_events (x y : Rect d k)
    (h : ∀ i j, Close (ε/16) (p.P i*x*q.P j) (p.P i*y*q.P j)) :
    Close ε x y := by
  have g := Close.sum fun i => Close.sum fun j => h i j
  simp only [← Matrix.mul_sum,q.ok.total,Matrix.mul_one,← Matrix.sum_mul,p.ok.total,
    Matrix.one_mul,Fintype.card_fin,Nat.cast_ofNat] at g
  exact g.mono (by linarith)

theorem piece (x : Rect d k) (c e : ℂ) (hc : ‖c‖ ≤ 1) (he : ‖e‖ ≤ 1)
    (h : 32*size x ≤ ε) : Close (ε/16) (c • x) (e • x) := by
  rw [Close, ← sub_smul, size,rectHSNorm_smul]
  have m := (norm_sub_le c e).trans (add_le_add hc he)
  exact (mul_le_mul_of_nonneg_right m (rectHSNorm_nonneg _ _)).trans (by
    change (1+1)*size x ≤ _
    linarith)

theorem compare (e : 0 ≤ ε) (f g : I → ℂ) (xf : ∀ i, ‖f i‖ ≤ 1) (xg : ∀ i, ‖g i‖ ≤ 1)
    (b : Bits) (h : ∀ i j, b j = true → f i ≠ g j → 32*size (p.P i*X*q.P j) ≤ ε) :
    Close ε (p.eval f * X * q.pick b) (X * q.eval g * q.pick b) := by
  apply by_events (p := p) (q := q)
  intro i j
  rw [Matrix.mul_assoc (p.P i) _ (q.P j), Matrix.mul_assoc _ (q.pick b),
    Matrix.mul_assoc (p.P i) _ (q.P j), Matrix.mul_assoc _ (q.pick b),Obs.pick,Obs.at_right]
  cases v : b j
  · simp only [bit, Bool.false_eq_true, ite_false,zero_smul,Matrix.mul_zero]
    exact (Close.refl _).mono (by linarith)
  simp only [bit,ite_true,one_smul]
  rw [← Matrix.mul_assoc (p.P i) _ (q.P j), ← Matrix.mul_assoc (p.P i),p.at_left,
    Matrix.smul_mul,Matrix.smul_mul, Matrix.mul_assoc X (q.eval g),q.at_right,
    Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc]
  by_cases a : f i = g j
  · rw [a]; exact (Close.refl _).mono (by linarith)
  exact piece _ _ _ (xf i) (xg j) (h i j v a)

theorem compare_full (e : 0 ≤ ε) (f g : I → ℂ) (xf : ∀ i, ‖f i‖ ≤ 1)
    (xg : ∀ i, ‖g i‖ ≤ 1) (h : ∀ i j, f i ≠ g j → 32*size (p.P i*X*q.P j) ≤ ε) :
    Close ε (p.eval f * X) (X * q.eval g) := by
  have t := compare e f g xf xg (fun _ => true) (fun i j _ => h i j)
  have w : q.pick (fun _ => true) = 1 := q.eval_one
  rwa [w,Matrix.mul_one,Matrix.mul_one] at t

theorem agree (e : 0 ≤ ε) (b c : Bits)
    (h : ∀ i j, b i ≠ c j → 32*size (p.P i*X*q.P j) ≤ ε) :
    Step ε X X (p.spin b) (q.spin c) :=
  compare_full e (fun i => pm (b i)) (fun i => pm (c i))
    (fun _ => (pm_norm _).le) (fun _ => (pm_norm _).le)
    (fun i j k => h i j fun t => k (congrArg pm t))

theorem restrict_agree (e : 0 ≤ ε) (b c g : Bits)
    (h : ∀ i j, g j = true → b i ≠ c j → 32*size (p.P i*X*q.P j) ≤ ε) :
    Close ε (L (p.spin b) X * q.pick g) (R (q.spin c) X * q.pick g) :=
  compare e (fun i => pm (b i)) (fun i => pm (c i))
    (fun _ => (pm_norm _).le) (fun _ => (pm_norm _).le) g
    (fun i j v k => h i j v fun t => k (congrArg pm t))

theorem select (e : 0 ≤ ε) (b c : Bits)
    (h : ∀ i j, b i ≠ c j → 32*size (p.P i*X*q.P j) ≤ ε) :
    Close ε (p.pick b * X) (X * q.pick c) :=
  compare_full e (fun i => bit (b i)) (fun i => bit (c i))
    (fun _ => bit_le _) (fun _ => bit_le _)
    (fun i j k => h i j fun t => k (congrArg bit t))

#print axioms agree
#print axioms restrict_agree
#print axioms select

end
end MIPStar.Connes.Square
