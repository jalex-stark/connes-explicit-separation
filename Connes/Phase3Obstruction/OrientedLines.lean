import Connes.Phase3Obstruction.OrientedWalk

/-! Compare one-dimensional and grid energies. As in FlexLines use
the half-form identity. Keep signed costs through the square mean. -/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open FiveSharp (half_form loss_mean mean_difference)
open Central (Linked linked_cube linked_avg)
open Accel (mean_root mean_pos)
noncomputable section
set_option maxHeartbeats 880000
set_option maxRecDepth 12000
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

theorem squareMean {f g : F → CMatrix d} {l : F → ℝ}
    (e : ∀ n, hsNorm (f n-g n) ≤ l n*δ) :
    hsNorm (avg f-avg g)^2 ≤ δ^2 * avg (fun n => l n^2) := by
  let m (n : F) := δ^2*l n^2
  have p (n : F) : 0 ≤ m n := by unfold m; positivity
  have b (n : F) : hsNorm (f n-g n) ≤ Real.sqrt (m n) :=
    Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ (hsNorm_nonneg _) (e n) 2).trans_eq
      (by unfold m; ring))
  rw [←avg_sub]
  apply (pow_le_pow_left₀ (hsNorm_nonneg _) ((hs_avg _).trans
    ((avg_mono b).trans (mean_root p))) 2).trans_eq
  rw [Real.sq_sqrt (mean_pos p)]
  exact avg_mul _ _

theorem halfSquare {A B C : CMatrix d} {r s : ℝ}
    (h : hsNorm (A-C)^2 ≤ r) (g : hsNorm (B-C)^2 ≤ s) :
    hsNorm ((1/2:ℝ) • (A+B) - C)^2 ≤ 1/2*(r+s) := by
  rw [show (1/2 : ℝ) • (A+B) - C = (1/2 : ℝ) • (A-C+(B-C)) by module,
    hs_scale,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [h,g,sq_nonneg (hsNorm (A-C)-hsNorm (B-C)),
    pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_add_le (A-C) (B-C)) 2]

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

#print axioms firstLine
#print axioms secondLine
end
end MIPStar.Connes.Phase3Obstruction.Oriented
