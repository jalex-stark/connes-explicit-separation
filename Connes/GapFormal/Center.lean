import Connes.GapFormal.Draw
import Connes.GapFormal.Separation

/-! Dinur/paper/costexpose.tex, eq:nu, and costprices.tex, eq:0628.
A common center under two independent and potentially unequal marginals. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh Image Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1000000

namespace Draw

variable {X Y ι : Type} [Fintype X] [Fintype Y] (p : Draw X) (q : Draw Y)
  (f : X → ι → ℂ) (g : Y → ι → ℂ)

/-- Real-weighted sum on the complex Hilbert space (eq:nu). -/
def mean := ∑ x, p.w x • f x

/-- Midpoint of the two unconditional means (eq:nu). -/
def center := (1/2:ℝ) • (p.mean f + q.mean g)

variable [Fintype ι]

/-- Mean square distance of a vector family from a proposed center (eq:nu). -/
def spread (v : ι → ℂ) := p.E fun x => N₂ (f x - v)

/-- Average of the two marginal spreads about the same vector (eq:nu). -/
def variation (v : ι → ℂ) := (p.spread f v + q.spread g v)/2

/-- A fixed left vector pairs linearly with the mean (eq:nu). -/
lemma mean_ip (v : ι → ℂ) : ip v (p.mean f) = p.E (fun x => ip v (f x)) := by
  simp only [E,mean,ip_sum_r,ip_smul_r]

/-- A fixed right vector pairs linearly with the mean (eq:nu). -/
lemma ip_mean (v : ι → ℂ) : ip (p.mean f) v = p.E (fun x => ip (f x) v) := by
  rw [ip_sym,p.mean_ip]
  exact p.cong fun x => ip_sym ..

/-- Expand the spread into the raw moment, center norm and cross term (eq:nu). -/
lemma spread_eq (v : ι → ℂ) :
    p.spread f v = p.E (fun x => N₂ (f x)) + N₂ v - 2*ip (p.mean f) v := by
  simp only [spread,sq_sub,p.sub,p.add,p.const,p.scale,ip_mean]

/-- A marginal spread is nonnegative (eq:nu). -/
lemma spread_nn (v : ι → ℂ) : 0 ≤ p.spread f v := p.nn fun _ => sq_nonnegative _

/-- The joint variation is nonnegative (eq:nu). -/
lemma variation_nn (v : ι → ℂ) : 0 ≤ p.variation q f g v :=
  div_nonneg (add_nonneg (p.spread_nn f v) (q.spread_nn g v)) (by norm_num)

/-- The squared norm of the mean is bounded by the mean squared norm (eq:nu). -/
lemma jensen : N₂ (p.mean f) ≤ p.E (fun x => N₂ (f x)) := by
  have h := p.spread_nn f (p.mean f)
  rw [spread_eq,ip_self] at h
  linarith only [h]

/-- Exact polarization at any center, in particular the chosen mean (eq:nu). -/
theorem polarize (v : ι → ℂ) :
    p.variation q f g v =
      (p.E (fun x => N₂ (f x)) + q.E (fun y => N₂ (g y)))/2 -
      N₂ (p.center q f g) + N₂ (p.center q f g - v) := by
  rw [variation,spread_eq,spread_eq,sq_sub,center,ip_smul_l,ip_add_l]
  ring

/-- Decompose the two raw moments into center energy and common variation (eq:nu). -/
theorem center_eq :
    N₂ (p.center q f g) + p.variation q f g (p.center q f g) =
      (p.E (fun x => N₂ (f x)) + q.E (fun y => N₂ (g y)))/2 := by
  rw [polarize,sub_self,show N₂ (0 : ι → ℂ) = 0 by simp [BridgeJoin.sq]]
  ring

/-- Independence enters exactly once in the inner product of the two means (eq:nu). -/
theorem independent :
    2*p.variation q f g (p.center q f g) ≤
    p.E (fun x => q.E (fun y => N₂ (f x - g y))) := by
  have h := p.center_eq q f g
  rw [center,sq_scale,sq_plus] at h
  have e : p.E (fun x => q.E (fun y => N₂ (f x - g y))) =
      p.E (fun x => N₂ (f x)) + q.E (fun y => N₂ (g y)) - 2*ip (p.mean f) (q.mean g) := by
    simp only [sq_sub,q.sub,q.add,q.scale,q.const,p.sub,p.add,p.scale,p.const,
      ← q.mean_ip,p.ip_mean]
  rw [e]
  have b := sq_nonnegative (p.mean f - q.mean g)
  rw [sq_sub] at b
  unfold center
  linarith only [h,b]

#print axioms jensen
#print axioms center_eq
#print axioms independent
end Draw
end MIPStar.GapFormal.Signal
