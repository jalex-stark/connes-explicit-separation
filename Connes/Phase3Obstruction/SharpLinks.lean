import Connes.Phase3Obstruction.SteepGap

/-! Use the links of SkewLink, AngleMean, FlexLines and OrientedLines
with a 65/64 factor. This gives up some additive precision in exchange
for a stronger relative gap on the five lamp averages. -/
namespace MIPStar.Connes.Phase3Obstruction.Sharp
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open FiveSharp (half_form loss_mean mean_difference)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

def factor : ℝ := 65 / 64

def Link (e a b : ℝ) : Prop :=
  a ≤ factor * b + 65 * e ^ 2 ∧ b ≤ factor * a + 65 * e ^ 2

variable {e a : ℝ}

variable {d : ℕ}

theorem young {A B : CMatrix d} (h : hsNorm (A - B) ≤ e) :
    (metric d).dot A A ≤ factor * (metric d).dot B B + 65 * e ^ 2 := by
  have h₀ := triangle A B 0
  rw [sub_zero, sub_zero] at h₀
  have hu : hsNorm A ≤ hsNorm B + e := by linarith only [h₀, h]
  rw [metric_self, metric_self, factor]
  linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) hu 2, sq_nonneg (hsNorm B - 64 * e)]

theorem link_sq {A B : CMatrix d} (h : hsNorm (A - B) ≤ e) :
    Link e ((metric d).dot A A) ((metric d).dot B B) :=
  ⟨young h, young (by rwa [hsNorm_sub_comm])⟩

variable {d : ℕ} {a b e t : ℝ}

def Linked (t a b : ℝ) : Prop :=
  a ≤ factor*b + 65*t ∧ b ≤ factor*a + 65*t

theorem of_link (h : Link e a b) (u : e^2 ≤ t) : Linked t a b :=
  ⟨by linarith only [h.1,u],by linarith only [h.2,u]⟩

theorem linked_avg {f g u : F → ℝ} (h : ∀ i, Linked (u i) (f i) (g i)) :
    Linked (avg u) (avg f) (avg g) := by
  have hl := avg_mono (f:=f) (g:=fun i => factor*g i + 65*u i) fun i => (h i).1
  have hr := avg_mono (f:=g) (g:=fun i => factor*f i + 65*u i) fun i => (h i).2
  simp only [avg_add,avg_mul] at hl hr
  exact ⟨hl,hr⟩

theorem linked_cube {f g : Array19 (CMatrix d)} {u : Array19 ℝ}
    (h : ∀ i j k, Linked (u i j k) a ((metric d).dot (f i j k) (g i j k))) :
    Linked (Accel.cube u) a ((dot3 (metric d)).dot f g) := by
  have w (i j : F) := linked_avg (f:=fun _ => a)
    (g:=fun k => (metric d).dot (f i j k) (g i j k)) (h i j)
  have v (i : F) := linked_avg (f:=fun _ => avg (fun _ => a))
    (g:=fun j => avg fun k => (metric d).dot (f i j k) (g i j k)) (w i)
  have s := linked_avg (f:=fun _ => avg fun _ => avg fun _ => a)
    (g:=fun i => avg fun j => avg fun k => (metric d).dot (f i j k) (g i j k)) v
  simpa only [avg_const] using s

variable {d : ℕ} {X : CMatrix d} {e : ℝ}

theorem linkStep (u v w : UnitaryMatrix d)
    (h : hsNorm (act (v * u) X - act w X) ≤ e) :
    let a := (metric d).dot X (X - act u X)
    let b := (metric d).dot (act v X) (act v X - act w X)
    (a ≤ factor * b + 65/2 * e^2) ∧ (b ≤ factor * a + 65/2 * e^2) := by
  let A := act (v * u) X - act v X
  let B := act w X - act v X
  have hA : (metric d).dot A A = 2 * (metric d).dot X (X - act u X) := by
    unfold A
    rw [act_mul, ← map_sub, act_dot, half_form]
  have hB : (metric d).dot B B = 2 * (metric d).dot (act v X) (act v X - act w X) := by
    unfold B
    rw [(metric d).sub, (metric d).sub', (metric d).sub', (metric d).sub',
      act_dot, act_dot, (metric d).flip (act w X) (act v X)]
    ring
  have hh : hsNorm (A - B) ≤ e := by
    unfold A B
    rwa [sub_sub_sub_cancel_right]
  have hl := link_sq hh
  rw [hA, hB] at hl
  dsimp only
  constructor <;> linarith only [hl.1, hl.2, sq_nonneg e]

#print axioms linkStep
end
end MIPStar.Connes.Phase3Obstruction.Sharp
