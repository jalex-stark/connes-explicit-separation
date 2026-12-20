import Connes.GapFormal.RollHash

/-! costtranscript.tex. Resolving the hash and the new challenge in that order. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))

open HS Matrix Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
namespace Rules
variable (s : Rules F G) (g : G)

/-- Test whether the incoming component of the supplied pair requires correction (sec:sums). -/
def ask (j : Step) (z : Wide.V F) (a : F × F) := s.need g j z a.1

variable (j : Step) (z : Wide.V F) (V : Report F → Matrix κ ι ℂ)
local notation "fresh" => (fun t => Function.update z j t)
local notation "pairAt" => (readPair s.alphabet)

/-- Bound the ungrouped correction contribution with the fresh challenge (sec:sums). -/
lemma solo (q : Fintype.card F = 2^18) :
    (Par).E (fun t => separate (pairAt t) (s.edge g j (fresh t)) V) ≤
      s.rate g j*(Par).E (fun t => separate (pairAt t) (s.ask g j (fresh t)) V) := by
  simp only [separate,Draw.sum,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  simp only [Draw.scale',ask,readPair,before,Draw.const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.individual g q j z v) (sqF_nn _)

/-- Combine the individual root test with the secret hash estimate (sec:sums). -/
theorem secret (q : Fintype.card F = 2^18) :
    (Par).E (fun t => (Keys).E fun k => grouped (supply s.alphabet t k)
      (fun a => s.edge g j (fresh t) a.1) V) ≤
    (Par).E (fun t => (Keys).E fun k =>
      s.rate g j*grouped (supply s.alphabet t k) (fun a => s.ask g j (fresh t) a.1) V +
      chi*grouped (pairAt t) (s.ask g j (fresh t)) V) := by
  have resolve (t : F) (b : F × F → Prop) :
      (Keys).E (fun k => grouped (supply s.alphabet t k) (fun a => b a.1) V) =
      (1-chi)*separate (pairAt t) b V+chi*grouped (pairAt t) b V :=
    Stage.hash (pairAt t) b V q
  simp only [Draw.add,Draw.const,Draw.scale,resolve]
  rw [mul_add (s.rate g j),mul_left_comm (s.rate g j) (1-chi)]
  refine add_le_add (le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (s.solo g j z V q) (by norm_num [chi])) ?_) ?_
  · exact mul_nonneg (s.rate_pos g j) (mul_nonneg (by norm_num [chi])
      ((Par).nn fun _ => grouped_nn _ _ _))
  · exact mul_le_mul_of_nonneg_left ((Par).mono fun t =>
      grouped_mono _ _ (fun _ h => h.1)) (by norm_num [chi])

#print axioms secret
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
