import Connes.GapFormal.RollLocal

/-! costtranscript.tex. Use both readings with one disagreement probability. -/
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
namespace Rules
variable (s : Rules F G) (j : Step) (z : Wide.V F) (k : Report F)
  (D : Projectors (Chain F) κ) (C : Projectors (Report F) ι)
  (K : Projectors G ι) (Y : Matrix κ ι ℂ)
local notation "D₃" => (HS.coarse D (triple j))
local notation "C₃" => (HS.coarse C (supply s.alphabet (z j) k))
local notation "D₂" => (HS.coarse D (fun a => Prod.fst (triple j a)))
local notation "C₂" => (HS.coarse C (readPair s.alphabet (z j)))

/-- Uniform squared coefficient for transferring both weighted readings (sec:sums). -/
def slope : ℝ := 2*1840/262144

/-- Bound a weighted indicator by a nonnegative upper bound on its weight (sec:sums). -/
lemma tag_max {r m : ℝ} (p : Prop) (hm : 0 ≤ m) (h : r ≤ m) : r*tag p ≤ m := by
  unfold tag
  split <;> simp [hm,h]

/-- Pay for both readings using one triple disagreement probability (sec:sums). -/
theorem two :
    √(s.asks j z k C K Y) ≤
      √(bill D K Y (s.due j z))+√(slope*s.price j z k D C Y) := by
  let w := fun g (a : Triple F) => s.rate g j*tag (s.ask g j z a.1)
  let v := fun g (a : F × F) => chi*tag (s.ask g j z a)
  have hw : ∀ g a, 0 ≤ w g a := fun _ _ => mul_nonneg (s.rate_pos _ _) (tag_nn _)
  have hv : ∀ g a, 0 ≤ v g a := fun _ _ => mul_nonneg chi_nn (tag_nn _)
  have hm : (0:ℝ) ≤ 1839/262144 := by norm_num
  have p := back D₃ C₃ K Y hm hw
    (fun g a => tag_max _ hm (by unfold rate; split <;> norm_num))
  have q := back D₂ C₂ K Y chi_nn hv (fun g a => tag_max _ chi_nn le_rfl)
  have h := pairTriangle (bill_nn _ _ _ hw) (bill_nn _ _ _ hv)
    (mul_nonneg hm (mul_nonneg (by norm_num) (wrong_nn _ _ _)))
    (mul_nonneg chi_nn (mul_nonneg (by norm_num) (wrong_nn _ _ _))) p q
  rw [bill_coarse,bill_coarse] at h
  refine h.trans (add_le_add (le_of_eq (congrArg Real.sqrt ?_)) (sqrt_le_sqrt ?_))
  · simp only [bill,w,v,due,ask,add_mul,sum_add_distrib]
  · have k₂ : wrong D₂ C₂ Y ≤ wrong D₃ C₃ Y :=
      Stage.forget D C Y (triple j) (supply s.alphabet (z j) k) Prod.fst
    rw [slope,price,chi]
    linarith only [k₂]

#print axioms two
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
