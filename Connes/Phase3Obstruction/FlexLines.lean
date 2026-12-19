import Connes.Phase3Obstruction.Flexible

/-!
Adapt SkewLines and SkewPair. The factor two in half_form
divides the quadratic error term. It survives averaging in all four indices.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown Crown.Grid ConnesSeven AltPort Residue
noncomputable section
set_option maxHeartbeats 1200000
open Skew (Link factor link_sq link_grid link_lift_sq grids off)
open FiveSharp (half_form loss_mean mean_difference)
variable {d : ℕ} {X : CMatrix d} {e : ℝ}

theorem linkStep (u v w : UnitaryMatrix d)
    (h : hsNorm (act (v * u) X - act w X) ≤ e) :
    let a := (metric d).dot X (X - act u X)
    let b := (metric d).dot (act v X) (act v X - act w X)
    (a ≤ factor * b + 33/2 * e^2) ∧ (b ≤ factor * a + 33/2 * e^2) := by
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

theorem linkLine {c : F → ℝ} {z δ : ℝ} (hc : avg (fun n => c n ^ 2) ≤ 2 * z^2)
    (u v : UnitaryMatrix d) (w : F → UnitaryMatrix d)
    (h : ∀ n : F, hsNorm (act (v * u ^ n.val) X - act (w n) X) ≤ c n * δ) :
    Link (z*δ) ((metric d).dot X (loss u X))
      ((metric d).dot (act v X) (act v X - avg (fun n => act (w n) X))) := by
  rw [loss_mean, ← mean_difference]
  let a (n : F) := (metric d).dot X (X - act (u ^ n.val) X)
  let b (n : F) := (metric d).dot (act v X) (act v X - act (w n) X)
  have step (n : F) := linkStep (u ^ n.val) v (w n) (h n)
  have f := avg_mono (f:=a) (g:=fun n => factor * b n + 33/2 * (c n*δ)^2)
    (fun n => (step n).1)
  have t := avg_mono (f:=b) (g:=fun n => factor * a n + 33/2 * (c n*δ)^2)
    (fun n => (step n).2)
  simp only [mul_pow,mul_comm _ (δ^2),avg_add,avg_mul] at f t
  change Link (z*δ) (avg a) (avg b)
  constructor <;> linarith only [f,t,mul_le_mul_of_nonneg_left hc (sq_nonneg δ)]

variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}
    (p : Flexible δ a b x y X)

include p

theorem firstMean :
    Link (1080*δ) ((metric d).dot X (loss x X))
      ((dot3 (metric d)).dot (lift19 a b X) (lift19 a b X - P (lift19 a b X))) := by
  apply link_grid
  intro i j k
  simp only [Pi.sub_apply]
  rw [← P_shift]
  exact linkLine (X:=X) fees.2.2.1 x (section19 a b i j k)
    (fun n => section19 a b (i+n) j (k-n*j)) (fun n => (p.powers n i j k).1)

theorem secondMean :
    Link (340*δ) ((metric d).dot X (loss y X))
      ((dot3 (metric d)).dot (lift19 a b X) (lift19 a b X - Q (lift19 a b X))) := by
  apply link_grid
  intro i j k
  simp only [Pi.sub_apply]
  rw [← Q_shift]
  exact linkLine (X:=X) fees.2.2.2 y (section19 a b i j k)
    (fun n => section19 a b i (j+n) k) (fun n => (p.powers n i j k).2)

theorem pairMean (hd : 0 ≤ δ) :
    let A := (metric d).dot X (loss x X)
    let B := (metric d).dot X (loss y X)
    let L := (metric d).dot (loss x X + loss y X) (loss x X + loss y X)
    let W := (dot3 (metric d)).dot (off a b X) (off a b X)
    (5/6*A + 2/3*B ≤ (33/32)^2 * L + 157000000*δ^2) ∧
    (63/64*A + 63/64*B ≤ (33/32)^2 * L + 157000000*δ^2 + 5*W) := by
  have l := (firstMean p).1
  have r := (secondMean p).1
  have w := (link_lift_sq a b (p.both hd)).2
  unfold factor at l r w
  obtain ⟨u,v⟩ := grids (metric d) (lift19 a b X)
  dsimp only [off]
  constructor
  · linarith only [l,r,w,u,sq_nonneg δ]
  · have h := (dot3 (metric d)).pos (off a b X)
    unfold off at h
    linarith only [l,r,w,v,h,sq_nonneg δ]

#print axioms pairMean
end
end MIPStar.Connes.Phase3Obstruction
