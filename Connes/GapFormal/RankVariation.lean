import Connes.GapFormal.ProbeVector
import Connes.GapFormal.CompactPOVM

/-! Dinur/paper/costdecode.tex sec:label. Perturb a feasible measurement
in an arbitrary vector direction and transfer the freed effect to i. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open scoped Classical
namespace Optimize
open HS Channel
variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable (D : A → Op ι) (T : POVM A ι) (u : ι → ℂ) (i : A) (t : ℝ)

/-- Attenuate the measurement along the chosen vector (sec:label). -/
def compress := (1 : Op ι) - t • ray u
/-- Coefficient of the mass removed by the common compression (sec:label). -/
def amount := 2*t-t^2*N₂ u

/-- Assign all removed mass to a selected outcome (sec:label). -/
def variant (a : A) := compress u t * T.E a * compress u t +
  if a = i then amount u t • ray u else 0

/-- The rank one correction restores the identity (sec:label). -/
lemma norm_change : compress u t*compress u t + amount u t • ray u = 1 := by
  rw [compress,amount,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,ray_square]
  module

/-- The perturbed family is a POVM for the allowed steps (sec:label). -/
lemma feasible (ht : 0 < t) (hr : t*N₂ u ≤ 2) : variant T u i t ∈ domain A ι := by
  constructor
  · intro a
    apply add_nonneg
    · apply self_nn (T.posSemidef a).nonneg
      rw [compress,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,
        star_trivial,(ray_nn u).posSemidef.isHermitian.eq]
    · split
      · apply smul_nonneg _ (ray_nn u)
        unfold amount
        nlinarith only [mul_le_mul_of_nonneg_left hr ht.le]
      · exact le_rfl
  · simp only [variant,sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,T.sum_eq_one,
      Matrix.mul_one,sum_ite_eq',mem_univ,if_true,norm_change]

#print axioms norm_change
#print axioms feasible
end Optimize
end MIPStar.GapFormal.ScalePrice
