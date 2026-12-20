import Connes.GapFormal.RollGroup

/-! costtranscript.tex prop:correction. Exact pairwise cross terms for the secret key. -/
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

/-- Collision probability for the secret linear hash (prop:correction). -/
def chi : ℝ := 1/262144

/-- Compute the expected contribution of one report pair under hashing (prop:correction). -/
lemma charge (q : Fintype.card F = 2^18) (i j : Report F) (x : ℝ) :
    (Keys).E (fun k => if Power.linear k i = Power.linear k j then x else 0) =
    (1-chi)*(if i = j then x else 0) + chi*x := by
  by_cases h : i = j
  · simp only [h,ite_true,Draw.const]
    ring
  have m := congrArg (· * x) (linear_collision q h)
  rw [if_neg h,mul_zero,zero_add,chi]
  simpa only [← Draw.scale',ite_mul,one_mul,zero_mul] using m

variable [DecidableEq A] (f : Report F → A) (b : A → Prop) (V : Report F → Matrix κ ι ℂ)

/-- Split the expected grouped norm into diagonal and collision contributions (prop:correction). -/
theorem hash (q : Fintype.card F = 2^18) :
    (Keys).E (fun k => grouped (fun i => (f i,Power.linear k i)) (fun a => b a.1) V) =
      (1-chi)*separate f b V + chi*grouped f b V := by
  have h (i : Report F) : tag (b (f i))*sqF (V i) =
      ∑ j, if i = j then tag (b (f i))*dot (V i) (V j) else 0 := by simp [sqF]
  simp only [expand_group,Prod.mk.injEq,Draw.sum,separate,h,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases k : f i = f j
  · simp only [k,true_and,ite_true]
    exact charge q i j _
  have l : i ≠ j := fun e => k (congrArg f e)
  simp [k,l,Draw.const]

#print axioms hash
end MIPStar.GapFormal.ScalePrice.First.Stage
