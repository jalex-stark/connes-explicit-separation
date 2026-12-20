import Connes.GapFormal.LawCenter

/-! correl.tex, sec:correl. Tensor the two covariance bounds. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y A B U V C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {ρ : ℝ}

variable [Fintype U] [Fintype V] [Fintype C] [Fintype D] {H : Game U V C D}

/-- Average first over the second pair, then over the first (sec:correl). -/
theorem nested (p : Correlation G ρ) (q : Correlation H ρ) (hr : 0 ≤ ρ)
    (ht : H.total ≠ 0) (f : X → U → ℝ) (g : Y → V → ℝ)
    (hf : L G (fun x => L H (f x)) = 0) (hg : R G (fun y => R H (g y)) = 0) :
    2 * avg G (fun x y => avg H (fun u v => f x u*g y v)) ≤
      ρ * (avg G (fun x _ => avg H (fun u _ => f x u^2)) +
           avg G (fun _ y => avg H (fun _ v => g y v^2))) := by
  have k := cov_weak p hr (fun x => L H (f x)) (fun y => R H (g y)) hf hg
  have h := avg_mono G fun x y => separate q hr ht (f x) (g y)
  rw [avg_scale,avg_add,avg_scale,avg_add,avg_sub,avg_scale,avg_scale,avg_add] at h
  exact h.trans (add_le_of_nonpos_right (sub_nonpos.mpr k))

#print axioms nested
end MIPStar.GapFormal.Law
