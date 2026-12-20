import Connes.GapFormal.PassIntegrate
import Connes.GapFormal.Actor

/-! sec:packed. Acting on opposite tensor factors. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Passage
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)

variable {A B C ι κ τ : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (l : Actor ι τ) (r : Actor κ τ) (M : Projectors A ι) (N : Projectors B κ)

/-- Measurements on opposite tensor factors commute (sec:packed). -/
lemma split_sides (h : Opposite l r) : Apart (l.pvm M) (r.pvm N) :=
  fun a b => h (M.E a) (N.E b)

/-- Tensor lifting respects grouping of outcomes (sec:packed). -/
lemma lift_group [DecidableEq C] (f : A → C) :
    group (l.pvm M) f = l.pvm (group M f) := by
  refine same_measure fun c => ?_
  simp only [pvm,group,BridgeHybrid.part,map_sum]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp

/-- Tensor lifting preserves sign observables (sec:packed). -/
lemma lift_obs (f : A → Bool) : obs (l.pvm M) f = l.op (obs M f) := by
  simp only [obs,pvm,map_sum,map_smul]

/-- Tensor lifting commutes with conjugation by a sign (sec:packed). -/
lemma lift_reflect (f : A → Bool) (J : Projectors C ι) :
    reflect (l.pvm M) f (l.pvm J) = l.pvm (reflect M f J) := by
  refine same_measure fun c => ?_
  simp only [reflect,lift_obs]
  simp only [pvm,map_mul]

/-- Multiplying the two local actions gives the tensor product (sec:packed). -/
lemma tensor (a : Op ι) (b : Op κ) :
    (left κ).op a * (right ι).op b = a ⊗ₖ b := by
  change (a ⊗ₖ (1 : Op κ)) * ((1 : Op ι) ⊗ₖ b) = _
  rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- A lifted comparison risk equals the bipartite event probability (sec:packed). -/
lemma played (v : ι × κ → ℂ) (loss : A → B → Bool) :
    risk ((left κ).pvm M) ((right ι).pvm N) v loss = event v M N loss := by
  rw [risk,sum_comm,event]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split
  · rw [mulVec_mulVec]
    simp only [pvm,tensor]
    exact BridgeWalsh.proj_sq M N (a,b) v
  exact rfl

/-- The reversed lifted comparison uses the transposed event (sec:packed). -/
lemma played_rev (v : ι × κ → ℂ) (loss : B → A → Bool) :
    risk ((right ι).pvm N) ((left κ).pvm M) v loss =
    event v M N (fun a b => loss b a) := by
  rw [risk_symm _ (split_sides _ _ M N Actor.apart).symm,played]

#print axioms lift_group
#print axioms lift_reflect
#print axioms played_rev
end MIPStar.GapFormal.ScalePrice.Passage
