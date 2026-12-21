import Connes.GapFormal.SkipLaw

/-! Dinur/paper/costrest.tex eq:inspect. Return the surviving mass and
the payment to the actual law, on arbitrary joint quantum answers. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample Play
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (a : Active X Y) (S : Play n X Y A B ι κ)
  (q : ℝ) (k : X → Y → A → B → ℝ)
open scoped Classical

/-- The joint mass of a specified mask and passing its inspections (eq:inspect). -/
def passMask (b : Mask n) :=
  expect (copies n G) (fun z => maskProb a q b z * given G S (Coin.inspected b) z)

/-- The payment, averaged over the complete mask (eq:inspect). -/
def payment (b : Mask n) :=
  expect (copies n G) (fun z => maskProb a q b z * score G S k (Coin.inspected b) z)

/-- The averaged inspection-mask probabilities sum to one (eq:inspect). -/
theorem masks_one (ht : G.total ≠ 0) :
    ∑ b : Mask n, expect (copies n G) (maskProb a q b) = 1 := by
  rw [← expect_sum (copies n G) (fun z b => maskProb a q b z)]
  simp only [maskProb,Coin.normalize_inspect,expect_const (copies n G) (fun _ => ht)]

/-- Evaluate one mask's pass probability by keeping its mass on accepting outcomes (eq:inspect). -/
lemma pass_one (b : Mask n) :
    passMask G a S q b = playMean G S (fun z u v =>
      Coin.mass (Coin.kept (a.word z) (checks G z u v) q) b) := by
  unfold passMask playMean given
  congr 1
  funext z
  simp only [Finset.mul_sum,Coin.kept_mass]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [AllAt,checks,maskProb]
  by_cases h : ∀ i ∈ Coin.inspected b, G.V (z i).1 (z i).2 (u i) (v i) = true
  · rw [if_pos h,if_pos h]
    ring
  · rw [if_neg h,if_neg h]
    ring

/-- The sum over passing masks is the joint survival probability (eq:inspect). -/
theorem masks_pass : (∑ b, passMask G a S q b) = passed G a S q := by
  simp_rw [pass_one]
  rw [playMean_sum]
  simp only [passed,Coin.pass_mask]

/-- Charge the uninspected positions on exactly the outcomes surviving this mask (eq:inspect). -/
theorem payment_eq (b : Mask n) :
    payment G a S q k b = playMean G S (fun z u v =>
      Coin.mass (Coin.kept (a.word z) (checks G z u v) q) b *
        ∑ i ∈ (Coin.inspected b)ᶜ, k (z i).1 (z i).2 (u i) (v i)) := by
  unfold payment playMean score scoreAt
  congr 1
  funext z
  simp only [Finset.mul_sum,Coin.kept_mass]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
  simp only [AllAt,checks,maskProb]
  by_cases h : ∀ i ∈ Coin.inspected b, G.V (z i).1 (z i).2 (u i) (v i) = true
  · rw [if_pos h,if_pos h]
    ring
  · rw [if_neg h,if_neg h]
    ring

end MIPStar.GapFormal.ScalePrice
