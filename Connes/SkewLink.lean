module

public import Connes.SkewGrid
public import Connes.SkewWalk

@[expose] public section
/-! SKEW §4. With a larger exact angle bound we can allow
the relative factor 33/32. Adapt FiveSharp.Young. -/
namespace MIPStar.Connes.Skew

open Crown Crown.Grid ThomGame.Analysis
noncomputable section

def factor : ℝ := 33 / 32

def Link (e a b : ℝ) : Prop :=
  a ≤ factor * b + 33 * e ^ 2 ∧ b ≤ factor * a + 33 * e ^ 2

variable {e a : ℝ}

theorem link_avg {f g : F → ℝ} (h : ∀ i, Link e (f i) (g i)) :
    Link e (avg f) (avg g) := by
  have hl := avg_mono (f := f) (g := fun i => factor * g i + 33 * e ^ 2) (fun i => (h i).1)
  have hr := avg_mono (f := g) (g := fun i => factor * f i + 33 * e ^ 2) (fun i => (h i).2)
  simp only [avg_add, avg_mul, avg_const] at hl hr
  exact ⟨hl, hr⟩

variable {d : ℕ}

theorem link_grid {f g : Array19 (CMatrix d)}
    (h : ∀ i j k, Link e a ((metric d).dot (f i j k) (g i j k))) :
    Link e a ((dot3 (metric d)).dot f g) := by
  have h₁ (i j : F) :
      Link e a ((prodForm (metric d)).dot (f i j) (g i j)) := by
    have ht := link_avg (f := fun _ => a) (g := fun k => (metric d).dot (f i j k) (g i j k)) (h i j)
    rw [avg_const] at ht
    exact ht
  have h₂ (i : F) :
      Link e a ((prodForm (prodForm (metric d))).dot (f i) (g i)) := by
    have ht := link_avg (f := fun _ => a)
      (g := fun j => (prodForm (metric d)).dot (f i j) (g i j)) (h₁ i)
    rw [avg_const] at ht
    exact ht
  have ht := link_avg (f := fun _ => a)
    (g := fun i => (prodForm (prodForm (metric d))).dot (f i) (g i)) h₂
  rw [avg_const] at ht
  exact ht

theorem young {A B : CMatrix d} (h : hsNorm (A - B) ≤ e) :
    (metric d).dot A A ≤ factor * (metric d).dot B B + 33 * e ^ 2 := by
  have h₀ := triangle A B 0
  rw [sub_zero, sub_zero] at h₀
  have hu : hsNorm A ≤ hsNorm B + e := by linarith only [h₀, h]
  rw [metric_self, metric_self, factor]
  linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) hu 2, sq_nonneg (hsNorm B - 32 * e)]

theorem link_sq {A B : CMatrix d} (h : hsNorm (A - B) ≤ e) :
    Link e ((metric d).dot A A) ((metric d).dot B B) :=
  ⟨young h, young (by rwa [hsNorm_sub_comm])⟩

theorem link_lift_sq (x y : UnitaryMatrix d) {X : CMatrix d} {R : Array19 (CMatrix d)}
    (h : ∀ i j k, hsNorm (lift19 x y X i j k - R i j k) ≤ e) :
    Link e ((metric d).dot X X) ((dot3 (metric d)).dot R R) := by
  apply link_grid
  intro i j k
  simpa only [lift19, act_dot] using link_sq (h i j k)

#print axioms link_lift_sq
end
end MIPStar.Connes.Skew
