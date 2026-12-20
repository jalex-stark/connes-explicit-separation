import Connes.GapFormal.Outcomes
import Connes.GapFormal.LumenRates
import Connes.Dinur.BeamTransfer

/-! Dinur/paper/costproduct.tex, eq:support and eq:countbound. The input here
is a surviving-trial estimate for joint strategies. No count, tail or pointwise
versus supremum assumptions are made. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Real Connes.Dinur Connes.Dinur.CountLaw Connes.Dinur.Transfer
set_option maxHeartbeats 1500000

variable {X Y A B I : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  (G : Game X Y A B) {n : ℕ}

/-- The estimates on the stack for a given next coordinate, averaged at fixed j (eq:support). -/
def Estimates (n : ℕ) (r : Rates) (p : I → Price) (c : I → Cut) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Play n X Y A B ι κ), 0.49 ≤ (G.pow n).winProb S.corr →
    ∀ i, Nonempty (Trial r (p i) (layer (c i).j (survive G S))
      (layer ((c i).j+1) (survive G S)) ((n:ℝ)-(c i).j))

/-- Same law of failure counts throughout the dual certificate, for each arbitrary joint finite
play. Apply the uniform bound before taking a supremum (eq:support). -/
theorem from_estimates {r : Rates} {p : I → Price} {c : I → Cut} {s : ℝ}
    (ht : G.total ≠ 0) (h : Estimates G n r p c)
    (ok : ∀ i, Admissible n r (p i) (c i)) (hs : 0.49 ≤ s)
    (certificate : ∀ {l : ℕ → ℝ}, (∀ f ≤ n, 0 ≤ l f) → (∑ f ∈ range (n+1), l f = 1) →
      (∀ i, (c i).Valid n l) → l 0 ≤ s) :
    (G.pow n).qValue ≤ s := by
  apply Game.qValue_le _ (by linarith)
  intro ι κ _ _ _ _ S
  by_cases lo : 0.49 ≤ (G.pow n).winProb S.corr
  · have L := counts G S ht
    rw [← zero_eq G S] at lo ⊢
    apply certificate L.pos L.mass
    intro i
    apply L.valid lo (ok i)
    rw [AtRow, pass_eq, pass_eq]
    exact h ι κ S (lo.trans_eq (zero_eq G S)) i
  exact (le_of_not_ge lo).trans hs

/-- Beam's uniform uncapped bound (eq:support). -/
theorem beam_power (ht : G.total ≠ 0)
    (h : Estimates G 5852 BeamRun.rates BeamRun.prices BeamRun.cuts) :
    (G.pow 5852).qValue ≤ 500022277/1001459503 :=
  from_estimates G ht h BeamRun.checked (by norm_num) BeamRun.count_bound

/-- Lumen's uniform uncapped bound (eq:support). -/
theorem lumen_power (ht : G.total ≠ 0)
    (h : Estimates G 6278 Lumen.rates Lumen.prices LumenRun.cuts) :
    (G.pow 6278).qValue ≤ 499302385/1000055333 :=
  from_estimates G ht h Lumen.checked (by norm_num) LumenRun.count_bound

/-- Uniform strict margins for the two published targets (eq:support). -/
theorem cutoff :
    500022277/1001459503 + 4*exp (-(87/10)) < 499961/1000000 ∧
    499302385/1000055333 + 4*exp (-(87/10)) < 499942/1000000 := by
  have e := sum_le_exp_of_nonneg (x:=87/100) (by norm_num) 10
  norm_num [sum_range_succ,Nat.factorial] at e
  have b : 2.38691 ≤ exp (87/100) := by linarith only [e]
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.38691) b 10
  rw [← exp_nat_mul,show (↑(10:ℕ):ℝ)*(87/100)=87/10 by norm_num] at g
  have tail : exp (-(87/10)) ≤ 1/2.38691^10 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    exact g
  constructor <;> linarith only [tail]

#print axioms from_estimates
#print axioms beam_power
#print axioms lumen_power
#print axioms cutoff
end MIPStar.GapFormal.Signal
