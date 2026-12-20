import Connes.GapFormal.Center
import Connes.GapFormal.Feasible

/-! Dinur/paper/costmoving.tex. The two conditional laws are used only
through their marginals and a maximal correlation bound. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1200000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]

/-- Scalar variance under a finite draw (sec:moving). -/
def variance (p : Draw X) (f : X → ℝ) := p.E (fun x => (f x)^2) - (p.E f)^2

/-- Mean squared vector norm minus the squared norm of its mean (sec:moving). -/
def var (p : Draw X) (f : X → ι → ℂ) := p.E (fun x => N₂ (f x)) - N₂ (p.mean f)

/-- Scalar covariance after centering. Use variable positive weights in Young's inequality, in
particular weights one and three halves (sec:moving). -/
structure Coupled (p : Draw X) (q : Draw Y) (μ : Draw (X × Y)) (s : ℝ) : Prop where
  left : ∀ f, μ.E (fun z => f z.1) = p.E f
  right : ∀ f, μ.E (fun z => f z.2) = q.E f
  cov : ∀ (f : X → ℝ) (g : Y → ℝ) (a : ℝ), 0 < a →
    2*|μ.E (fun z => f z.1*g z.2) - p.E f*q.E g| ≤
      s*(a*variance p f+a⁻¹*variance q g)

variable {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s : ℝ}

/-- Vector variance is nonnegative by convexity (sec:moving). -/
lemma var_nn (p : Draw X) (f : X → ι → ℂ) : 0 ≤ var p f := sub_nonneg.mpr (p.jensen f)

/-- The raw second moment bounds the variance (sec:moving). -/
lemma var_le (p : Draw X) (f : X → ι → ℂ) : var p f ≤ p.E (fun x => N₂ (f x)) :=
  sub_le_self _ (sq_nonnegative _)

/-- Separate variance from the squared offset of the center (sec:moving). -/
lemma var_spread (p : Draw X) (f : X → ι → ℂ) (v : ι → ℂ) :
    p.spread f v = var p f + N₂ (p.mean f-v) := by
  rw [Draw.spread_eq,var,sq_sub]
  ring

/-- The mean minimizes mean square distance (sec:moving). -/
lemma var_at (p : Draw X) (f : X → ι → ℂ) (v : ι → ℂ) : var p f ≤ p.spread f v := by
  rw [var_spread]
  exact le_add_of_nonneg_right (sq_nonnegative _)

omit [Fintype ι] in
/-- The real and imaginary parts of a vector mean are coordinate means (sec:moving). -/
lemma mean_coords (p : Draw X) (f : X → ι → ℂ) (i : ι) :
    (p.mean f i).re = p.E (fun x => (f x i).re) ∧
    (p.mean f i).im = p.E (fun x => (f x i).im) := by
  simp [Draw.mean,Draw.E,Finset.sum_apply,Complex.real_smul]

/-- Decompose vector variance into real and imaginary scalar variances (sec:moving). -/
lemma var_coords (p : Draw X) (f : X → ι → ℂ) :
    var p f = ∑ i, (variance p (fun x => (f x i).re) + variance p (fun x => (f x i).im)) := by
  simp only [var,sq_coords,p.sum,p.add,(mean_coords ..).1,(mean_coords ..).2,
    ← sum_sub_distrib,variance]
  exact sum_congr rfl fun i _ => by ring

namespace Coupled
variable (h : Coupled p q μ s)
include h

/-- Transposing the joint draw preserves its correlation bound (sec:moving). -/
lemma swap : Coupled q p (μ.map Prod.swap) s := by
  constructor
  · intro f
    exact (μ.map_E _ _).trans (h.right f)
  · intro f
    exact (μ.map_E _ _).trans (h.left f)
  · intro f g a ha
    have k := h.cov g f a⁻¹ (inv_pos.mpr ha)
    simp only [inv_inv] at k
    rw [Draw.map_E,show (fun z : X × Y => f z.swap.1 * g z.swap.2) =
      (fun z => g z.1*f z.2) by funext z; exact mul_comm ..,mul_comm (q.E f),add_comm]
    exact k

/-- Vector version, proved by adding real coordinate inequalities (sec:moving). -/
theorem corr (f : X → ι → ℂ) (g : Y → ι → ℂ) {a : ℝ} (ha : 0 < a) :
    2*|μ.E (fun z => ip (f z.1) (g z.2)) - ip (p.mean f) (q.mean g)| ≤
      s*(a*var p f+a⁻¹*var q g) := by
  simp only [real_pair,μ.sum,μ.add,(mean_coords ..).1,(mean_coords ..).2,
    var_coords,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  linarith only [h.cov (fun x => (f x i).re) (fun y => (g y i).re) a ha,
    h.cov (fun x => (f x i).im) (fun y => (g y i).im) a ha]

#print axioms swap
#print axioms corr
end Coupled
end MIPStar.GapFormal.Moving
