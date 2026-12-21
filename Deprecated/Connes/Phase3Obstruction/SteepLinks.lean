import Connes.Phase3Obstruction.SteepTilt
import Deprecated.Connes.Phase3Obstruction.CenterOrbit

/-! Use the links of SkewLink, AngleMean, FlexLines and OrientedLines
with a 129/128 factor. This gives up some additive precision in exchange
for a stronger relative gap on the five lamp averages. -/
namespace MIPStar.Connes.Phase3Obstruction.Steep
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open FiveSharp (half_form loss_mean mean_difference)
open Oriented (all Chart)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

def factor : ℝ := 129 / 128

def Link (e a b : ℝ) : Prop :=
  a ≤ factor * b + 129 * e ^ 2 ∧ b ≤ factor * a + 129 * e ^ 2

variable {e a : ℝ}

variable {d : ℕ}

theorem young {A B : CMatrix d} (h : hsNorm (A - B) ≤ e) :
    (metric d).dot A A ≤ factor * (metric d).dot B B + 129 * e ^ 2 := by
  have h₀ := triangle A B 0
  rw [sub_zero, sub_zero] at h₀
  have hu : hsNorm A ≤ hsNorm B + e := by linarith only [h₀, h]
  rw [metric_self, metric_self, factor]
  linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) hu 2, sq_nonneg (hsNorm B - 128 * e)]

theorem link_sq {A B : CMatrix d} (h : hsNorm (A - B) ≤ e) :
    Link e ((metric d).dot A A) ((metric d).dot B B) :=
  ⟨young h, young (by rwa [hsNorm_sub_comm])⟩

variable {d : ℕ} {a b e t : ℝ}

def Linked (t a b : ℝ) : Prop :=
  a ≤ factor*b + 129*t ∧ b ≤ factor*a + 129*t

theorem of_link (h : Link e a b) (u : e^2 ≤ t) : Linked t a b :=
  ⟨by linarith only [h.1,u],by linarith only [h.2,u]⟩

theorem linked_avg {f g u : F → ℝ} (h : ∀ i, Linked (u i) (f i) (g i)) :
    Linked (avg u) (avg f) (avg g) := by
  have hl := avg_mono (f:=f) (g:=fun i => factor*g i + 129*u i) fun i => (h i).1
  have hr := avg_mono (f:=g) (g:=fun i => factor*f i + 129*u i) fun i => (h i).2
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
    (a ≤ factor * b + 129/2 * e^2) ∧ (b ≤ factor * a + 129/2 * e^2) := by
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

variable {d : ℕ} {a b x y : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {c : F → F → F → ℝ} {t : F → F → ℝ}

theorem line (u v : UnitaryMatrix d) (w : F → UnitaryMatrix d) (l : F → ℝ)
    (e : ∀ n, hsNorm (act (v*u^n.val) X - act (w n) X) ≤ l n * δ) :
    Linked ((δ^2/2)*avg (fun n => l n^2))
      ((metric d).dot X (loss u X))
      ((metric d).dot (act v X) (act v X-avg (fun n => act (w n) X))) := by
  rw [loss_mean,←mean_difference,←avg_mul]
  apply linked_avg
  intro n
  have z := linkStep _ _ _ (e n)
  constructor <;> linarith only [z.1,z.2]

variable (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1)
include p hx

theorem firstLine :
    Linked ((δ^2/2)*all c) ((metric d).dot X (loss x X))
      ((dot3 (metric d)).dot (lift19 a b X) (lift19 a b X-P (lift19 a b X))) := by
  have e : (δ^2/2)*all c = Accel.cube
      (fun _ j k => δ^2/2*avg (fun n => c j k n^2)) := by
    simp only [all,Accel.cube,avg_mul,avg_const]
  rw [e]
  apply linked_cube
  intro i j k
  simp only [Pi.sub_apply]
  rw [←P_shift]
  apply line x (section19 a b i j k) (fun n => section19 a b (i+n) j (k-n*j))
  intro n
  exact ((p i j k n).1.action hx).trans_eq (by ring)

theorem secondLine :
    Linked ((δ^2/2)*all (fun _ => t)) ((metric d).dot X (loss y X))
      ((dot3 (metric d)).dot (lift19 a b X) (lift19 a b X-Q (lift19 a b X))) := by
  have e : (δ^2/2)*all (fun _ => t) = Accel.cube
      (fun _ _ k => δ^2/2*avg (fun n => t k n^2)) := by
    simp only [all,Accel.cube,avg_mul,avg_const]
  rw [e]
  apply linked_cube
  intro i j k
  simp only [Pi.sub_apply]
  rw [←Q_shift]
  apply line y (section19 a b i j k) (fun n => section19 a b i (j+n) k)
  intro n
  exact ((p i j k n).2.action hx).trans_eq (by ring)

end
end MIPStar.Connes.Phase3Obstruction.Steep
