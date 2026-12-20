import Connes.GapFormal.RampPolynomial

/-! Spectral comparison in costscaleprice.tex at an individual scale. -/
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

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

variable (h : ∀ z, 0 ≤ G z) {p q : ℝ → ℝ}

/-- The price in terms of the linear and quadratic traces of the cutoff (sec:scaleprice). -/
def score (X : Op ι) :=
  (gain-123/100)*(1-powerRatio)*tr X + (123/100)*(1-1/t)*tr (X^2)

/-- The retained penalty in the trace of the averaged cutoff (sec:scaleprice). -/
def reward {X : Op ι} (a : 0 ≤ X) := tr (fc a (retained ∘ affine))

variable {X Y : Op ι} (a : 0 ≤ X)

/-- Express the quadratic score as a spectral trace (sec:scaleprice). -/
lemma quad_trace : tr (fc a Penalty.quadratic) = score X := by
  have l : Penalty.quadratic = ((gain-123/100)*(1-powerRatio)) • (id : ℝ → ℝ) +
      ((123/100)*(1-1/t)) • (id : ℝ → ℝ)^2 := rfl
  rw [l,map_add,map_smul,map_smul,map_pow,fc_id,tr_add,tr_smul,tr_smul,score]

/-- Apply the scalar certificate to the spectrum at a single scale (sec:scaleprice). -/
lemma compare (c : Certificate p q) (b : X ≤ 1) (d : 0 ≤ Y) :
    score X - reward a ≤ powerRatio*tr (fc a p) - tr (fc a q * (X-Y)) := by
  have o : 0 ≤ fc a q := by
    rw [← map_zero (fc a)]
    exact fc_le a fun i => c.pos _ (eig_nonneg a i) (spectrum_upper a b i)
  have e : fc a (q*id - powerRatio • p + Penalty.quadratic) ≤ fc a (retained ∘ affine) := by
    apply fc_le a
    intro i
    change q (eig a i) * eig a i - powerRatio * p (eig a i) + _ ≤ _
    rw [mul_comm]
    exact c.compare _ (eig_nonneg a i) (spectrum_upper a b i)
  have l := HS.mono e
  rw [map_add,map_sub,map_mul,map_smul,fc_id,tr_add,tr_sub,tr_smul,quad_trace] at l
  rw [reward,Matrix.mul_sub,tr_sub]
  linarith only [l,HS.positive_pair o d]

#print axioms compare
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
