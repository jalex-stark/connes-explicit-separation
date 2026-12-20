import Connes.GapFormal.RollForward

/-! costtranscript.tex. Weighted return, with no commutation of the two prefix-side projectors. -/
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
  (D : Projectors A κ) (C : Projectors A ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Combine two pairs of root costs by the Euclidean triangle inequality (sec:sums). -/
lemma pairTriangle {x y a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (u : √x ≤ √a+√c) (v : √y ≤ √b+√d) : √(x+y) ≤ √(a+b)+√(c+d) := by
  have k := Signal.sum_triangle (T:=Bool) (h:=fun t => if t then x else y)
    (f:=fun t => if t then a else b) (g:=fun t => if t then c else d)
    (by rintro (_|_) <;> simp [ha,hb]) (by rintro (_|_) <;> simp [hc,hd])
    (by rintro (_|_) <;> simp [(sqrt_le_iff.mp u).2,(sqrt_le_iff.mp v).2])
  simpa only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] using k

/-- Return a weighted sequential comparison without commuting its two measurements (sec:sums). -/
theorem back {w : G → A → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hw : ∀ g a, 0 ≤ w g a) (h : ∀ g a, w g a ≤ m) :
    √(seqCost C K Y w) ≤ √(bill D K Y w)+√(m*(2*wrong D C Y)) := by
  rw [seqCost,bill,sum_comm,sum_comm (f:=fun g a => w g a*sqF (D.E a*Y*K.E g)),
    ← read_difference,Finset.mul_sum]
  refine Signal.sum_triangle
    (fun _ => sum_nonneg fun _ _ => mul_nonneg (hw _ _) (sqF_nn _))
    (fun _ => mul_nonneg hm (sqF_nn _)) ?_
  intro a
  rw [← resolve_r K (D.E a*Y-Y*C.E a),Finset.mul_sum]
  suffices l : √(∑ g, w g a*sqF (Y*C.E a*K.E g)) ≤
      √(∑ g, w g a*sqF (D.E a*Y*K.E g)) +
      √(∑ g, m*sqF ((D.E a*Y-Y*C.E a)*K.E g)) from (sqrt_le_iff.mp l).2
  refine Signal.sum_triangle (fun _ => mul_nonneg (hw _ _) (sqF_nn _))
    (fun _ => mul_nonneg hm (sqF_nn _)) ?_
  intro g
  have e := mul_le_mul_of_nonneg_left
    (pay_diff (Y*C.E a*K.E g) (D.E a*Y*K.E g)) (hw g a)
  rw [← Matrix.sub_mul,← sq_sqrt (hw g a),← mul_pow,mul_add,sq_sqrt (hw g a)] at e
  rw [sqrt_mul (hw _ _),sqrt_mul hm]
  refine e.trans ?_
  gcongr
  exact h _ _

#print axioms pairTriangle
#print axioms back
end MIPStar.GapFormal.ScalePrice.First.Stage
