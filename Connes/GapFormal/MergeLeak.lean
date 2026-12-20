import Connes.GapFormal.MergeSlices

/-! Dinur/paper/costshort.tex eq:merged for the shared-coefficient
law specified by Dinur/paper/costreuse.tex. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (P : Projectors A ι) (M : POVM B ι) (u : ι → ℂ)

/-- The first coarsening retains at least the square of the noncollision fraction of the leakage
(eq:merged). -/
theorem first_leak (m : Masks A) :
    (1-chi)^2*leak P M u ≤ m.random.E (fun k => leak (HS.coarse P k) M u) := by
  have e (d : B) :
      m.random.E (fun k => N₂ (HS.pinch (HS.coarse P k) (M.E d) *ᵥ u)) ≤
      (1-chi)^2*N₂ (HS.pinch P (M.E d) *ᵥ u) + chi*N₂ (M.E d *ᵥ u) +
      chi*(1-chi)*(∑ x, ∑ y, N₂ (slice P M u d x y)) := by
    have h := sum_le_sum (s:=univ) fun x _ => first m (slice P M u d x) x
    simp only [at_merge,at_all,at_self,sum_add_distrib,← Finset.mul_sum,
      ← Draw.sum,resolve] at h
    exact h
  have h := sum_le_sum (s:=univ) fun d _ => e d
  simp only [sum_add_distrib,← Finset.mul_sum] at h
  have hp := mul_le_mul_of_nonneg_left (povm_cap M u) (show 0 ≤ chi by norm_num [chi])
  have hr := mul_le_mul_of_nonneg_left (slice_cap P M u)
    (show 0 ≤ chi*(1-chi) by norm_num [chi])
  simp only [leak,Draw.sub,Draw.const,Draw.sum]
  linarith only [hp,hr,h]

/-- Both masks retain the same norm coefficient (eq:merged). -/
theorem merged (P : Projectors F ι) (M : POVM F ι) (m : Masks F) :
    (1-chi)^3*leak P M u ≤
    m.coupled.E (fun z => leak (HS.coarse P z.1) (localPOVM M z.2) u) := by
  have h := mul_le_mul_of_nonneg_left (first_leak P M u m)
    (show 0 ≤ 1-chi by norm_num [chi])
  rw [pow_succ',mul_assoc]
  refine h.trans_eq ?_
  simp only [Masks.coupled,Masks.random,Draw.bind_E,Draw.product_E,second_leak,Draw.scale]

#print axioms first_leak
#print axioms merged
end Leakage
end MIPStar.GapFormal.ScalePrice
