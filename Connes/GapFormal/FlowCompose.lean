import Connes.GapFormal.FlowMotion

/-! Composition in finite spectral calculus and the two test operators
in costreuse.tex. The outer function need only be defined on the spectrum. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

open BridgeLift Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)


/-- Compose spectral functions on a positive intermediate operator (sec:reuse). -/
lemma fc_comp (f : ℝ → ℝ) (g : 0 ≤ fc a f) (u : ℝ → ℝ) :
    fc g u = fc a (u ∘ f) := by
  have m (i : ι) :
      (basis a).E i * fc g u = (basis a).E i * fc a (u ∘ f) := by
    rw [fc_point g u (a := f (eig a i)) (mul_act a i (f ∘ eig a))]
    exact (mul_act a i ((u ∘ f) ∘ eig a)).symm
  rw [← Matrix.one_mul (fc g u),← Matrix.one_mul (fc a (u ∘ f)),← (basis a).sum]
  exact (Matrix.sum_mul ..).trans ((sum_congr rfl fun i _ => m i).trans
    (Matrix.sum_mul ..).symm)

/-- The first penalty operator is positive (sec:reuse). -/
lemma fc_first : 0 ≤ fc a first := by
  rw [← map_zero (fc a)]
  exact fc_le a fun i => first_pos _

/-- The second penalty operator is positive (sec:reuse). -/
lemma fc_second : 0 ≤ fc a second := by
  rw [← map_zero (fc a)]
  exact fc_le a fun i => second_pos _

/-- The second penalty is below the scalar upper price (sec:reuse). -/
lemma second_box : fc a second ≤ β • (1:Op ι) := by
  rw [← map_one (fc a),← map_smul]
  apply fc_le
  intro i
  rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact second_le _

/-- The first penalty agrees with the untruncated deficit on its support (sec:reuse). -/
lemma first_support : (1-X)*fc a first = fc a first*fc a first := by
  have e : (1-id : ℝ → ℝ)*first = first*first := by
    funext s
    change (1-s)*max (1-s) 0 = max (1-s) 0*max (1-s) 0
    rcases le_total (1-s) 0 with h|h
    · simp [max_eq_right h]
    rw [max_eq_left h]
  simpa only [map_mul,map_sub,map_one,fc_id] using congrArg (fc a) e

#print axioms fc_comp
#print axioms first_support
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
