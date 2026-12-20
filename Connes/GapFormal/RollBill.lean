import Connes.GapFormal.RollSecret
import Connes.GapFormal.FullEvents

/-! costtranscript.tex. Label-weighted arrays on the two sides of the comparison. -/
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

open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
  (D : Projectors L κ) (C : Projectors P ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Weighted sum of squared blocks for opposite measurements (sec:sums). -/
def bill (w : G → L → ℝ) :=
  ∑ g, ∑ l, w g l*sqF (D.E l*Y*K.E g)

/-- Weighted sum after two successive measurements on one side (sec:sums). -/
def seqCost (w : G → P → ℝ) :=
  ∑ g, ∑ i, w g i*sqF (Y*C.E i*K.E g)

/-- Nonnegative weights give nonnegative opposite cost (sec:sums). -/
lemma bill_nn {w : G → L → ℝ} (h : ∀ g l, 0 ≤ w g l) : 0 ≤ bill D K Y w :=
  sum_nonneg fun g _ => sum_nonneg fun l _ => mul_nonneg (h g l) (sqF_nn _)

omit [DecidableEq κ] in
/-- Nonnegative weights give nonnegative sequential cost (sec:sums). -/
lemma seq_nn {w : G → P → ℝ} (h : ∀ g i, 0 ≤ w g i) : 0 ≤ seqCost C K Y w :=
  sum_nonneg fun g _ => sum_nonneg fun i _ => mul_nonneg (h g i) (sqF_nn _)

variable [DecidableEq A]

/-- Pull a coarse opposite measurement back to its original outcomes (sec:sums). -/
lemma bill_coarse (f : L → A) (w : G → A → ℝ) :
    bill (HS.coarse D f) K Y w = bill D K Y (fun g l => w g (f l)) := by
  refine sum_congr rfl fun g _ => ?_
  simp only [Matrix.mul_assoc,HS.coarse,group_l,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp [mul_ite]

omit [DecidableEq κ] in
/-- Express the sequential cost of a coarse measurement by grouped blocks (sec:sums). -/
lemma seq_coarse (f : P → A) (b : G → A → Prop) (w : G → ℝ) :
    seqCost (HS.coarse C f) K Y (fun g a => w g*tag (b g a)) =
    ∑ g, w g*grouped f (b g) (fun i => Y*C.E i*K.E g) := by
  simp only [seqCost,grouped,Finset.mul_sum,mul_assoc]
  refine sum_congr rfl fun g _ => sum_congr rfl fun a _ => ?_
  simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum,Matrix.sum_mul]
  congr 3
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

/-- Identify the indicator-weighted cost with the corresponding event mass (sec:sums). -/
lemma bill_mass (b : G → L → Prop) :
    bill D K Y (fun g l => tag (b g l)) = mass D K Y (fun l g => decide (b g l)) := by
  rw [bill,sum_comm]
  simp only [tag,ite_mul,one_mul,zero_mul,mass,decide_eq_true_eq]

#print axioms bill_coarse
#print axioms seq_coarse
#print axioms bill_mass
end MIPStar.GapFormal.ScalePrice.First.Stage
