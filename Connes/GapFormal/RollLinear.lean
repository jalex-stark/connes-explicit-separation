import Connes.GapFormal.RollMean

/-! costtranscript.tex. The decoder marginal is independent of every challenge. -/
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
local notation "Pk" => (Draw.uniform (Packet F))
variable [DecidableEq ι] [DecidableEq κ] [Fintype G]
  (D : Full F κ) (C : Prefix F ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

variable (w u : Wide.V F → G → Chain F → ℝ)

/-- The transcript mean distributes over addition (sec:sums). -/
lemma mean_add :
    mean D K Y (fun z g a => w z g a+u z g a) = mean D K Y w+mean D K Y u := by
  simp only [mean,bill,add_mul,sum_add_distrib,Draw.add]

/-- A constant factor pulls outside the transcript mean (sec:sums). -/
lemma mean_mul (x : ℝ) :
    mean D K Y (fun z g a => x*w z g a) = x*mean D K Y w := by
  simp only [mean,bill,mul_assoc,← Finset.mul_sum,Draw.scale]

/-- Exchange the transcript mean and a sum over stages (sec:sums). -/
lemma mean_sum (v : A → Wide.V F → G → Chain F → ℝ) :
    mean D K Y (fun z g a => ∑ j, v j z g a) = ∑ j, mean D K Y (v j) := by
  simp only [mean,bill,Finset.sum_mul,← Draw.sum]
  refine Draw.cong _ fun p => ?_
  rw [sum_comm (f:=fun j g => ∑ a, v j p.1 g a*sqF ((D p).E a*Y*K.E g))]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Sum out the transcript when the weight depends only on challenge and label (sec:sums). -/
lemma mean_bare (b : Wide.V F → G → ℝ) :
    mean D K Y (fun z g _ => b z g) =
    ∑ g, (Pts).E (fun z => b z g)*sqF (Y*K.E g) := by
  simp only [mean,bill,Matrix.mul_assoc,← Finset.mul_sum,resolve_l,Draw.sum,uniform_prod,
    Draw.const,Draw.scale']

namespace Rules
variable (s : Rules F G) (j : Step)

/-- Indicator of the exceptional degree drop (sec:sums). -/
def lost (z : Wide.V F) (g : G) (_ : Chain F) := tag (s.lostHigh g z)
/-- Indicator of a label with excess degree at some stage (sec:sums). -/
def flagged (_ : Wide.V F) (g : G) (_ : Chain F) := tag (s.high g)

/-- Charge the missed degree event to the label marginal (sec:sums). -/
theorem drop_bound : mean D K Y s.lost ≤ 9/1000*mean D K Y s.flagged := by
  unfold lost flagged
  rw [mean_bare D K Y (fun z g => tag (s.lostHigh g z)),
    mean_bare D K Y (fun _ g => tag (s.high g))]
  simp only [Draw.const,Finset.mul_sum,← mul_assoc]
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_right ?_ (sqF_nn _)
  by_cases k : s.high g = true
  · simpa only [tag,if_pos k] using s.rare g
  simpa only [tag,if_neg k] using s.rare g

#print axioms drop_bound
end Rules
#print axioms mean_sum
end MIPStar.GapFormal.ScalePrice.First.Stage
