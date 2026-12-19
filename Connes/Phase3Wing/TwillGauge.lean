import Connes.Phase3Wing.TwillRates
import Connes.Phase3Wing.TwillCharge

/-! The central nine pairs form an injective subgrid. Use their actual
prices to move the square. Copies of a question keep their own prices. -/
namespace MIPStar.Connes.Phase3Wing.Twill
open Square Matrix AltPort Finset Mux Phase3Small Phase3Gap
open Tradeoff.SingleRect (cut')
open Double (bitA bitB)
noncomputable section
variable {d k : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {T : Rect d k} {δ : ℝ} {g : Grid X Y}
  {P : X → Meter (I × A) d} {Q : Y → Meter (I × B) k}

theorem restrict_sum {U V : Type} [Fintype U] [Fintype V]
    {f : U → V} (hi : Function.Injective f) (h : V → ℝ) (hp : ∀ x, 0 ≤ h x) :
    (∑ i, h (f i)) ≤ ∑ x, h x := by
  classical
  rw [← sum_image (f:=h) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hp x)

namespace Rates
variable (s : Rates g P Q T δ)

def fees (i j : J) := 2 * s.u (g.x i) (g.y j)

theorem budget : Phase3Small.energy s.fees ≤ 4*δ^2 := by
  simp only [Phase3Small.energy,fees,mul_pow,show (2:ℝ)^2 = 4 by norm_num,← mul_sum]
  rw [sum_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ s.energy) (by norm_num)
  have hx : Function.Injective g.x := Function.LeftInverse.injective g.rx
  have hy : Function.Injective g.y := Function.LeftInverse.injective g.cy
  apply le_trans _ (restrict_sum hx (fun x => ∑ y, s.u x y ^ 2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun i _ => restrict_sum hy (fun y => s.u (g.x i) y ^ 2) (fun _ => sq_nonneg _)

set_option maxHeartbeats 1200000 in
theorem gauge : ∃ a b c, a ≤ 7/2*δ ∧ Orbit.drift a b c ≤ 83*δ ∧
    Nonempty (Gauge (s.links.snap (cover g)) a b c) := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => s.fees 0 j) univ_nonempty
  obtain ⟨m,_,hm⟩ := exists_max_image univ (colCost s.fees) univ_nonempty
  have nn (i k : J) : 0 ≤ s.fees i k := mul_nonneg (by norm_num) (s.good _ _)
  have cn (k : J) : 0 ≤ colCost s.fees k := sum_nonneg fun _ _ => nn _ _
  refine ⟨_,_,_,?_,Opt.price s.pos s.budget j m,⟨s.fees,
    div_nonneg (add_nonneg (sum_nonneg fun _ _ => cn _) (nn _ _)) (by norm_num),
    div_nonneg (nn _ _) (by norm_num),
    add_nonneg (cn _) (div_nonneg (sum_nonneg fun _ _ => nn _ _) (by norm_num)),?_,?_,?_,?_⟩⟩
  · linarith only [shift_cost s.pos s.budget j]
  · intro i k
    apply from_pick
    rw [Links.snap,pick_obs,pick_obs,fees,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have h := s.step (g.x i) (g.y k) true
    rw [g.rx,g.cy] at h
    exact h
  · intro k
    linarith only [hj k (mem_univ _)]
  · intro k l
    rw [Links.snap,pick_obs,pick_obs]
    have h := s.step (g.x 0) (g.y k) l
    rw [g.rx,g.cy] at h
    apply h.mono
    have e := hj k (mem_univ _)
    unfold fees at e ⊢
    linarith only [e]
  · intro k
    exact add_le_add_left (hm k (mem_univ _)) _

#print axioms budget
#print axioms gauge
end Rates
end
end MIPStar.Connes.Phase3Wing.Twill
