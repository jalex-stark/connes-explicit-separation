import Connes.GapFormal.FlowQuadratic

/-! costflow.tex eq:Euler prior to taking the Hermitian part. -/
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

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

namespace Choice
include k

/-- Test the first variation at the optimizer against any matrix (eq:Euler). -/
lemma stationary_pair (a : 0 ≤ T) (g : 0 < u₀) (Z : Op ι) :
    dot Z (G₁*B) = dot Z (u₀ • B) := by
  have c : dot (Z*B) G₁ = dot Z (G₁*B) := by
    rw [dot,conjTranspose_mul,k.star,Matrix.mul_assoc,rotate B,Matrix.mul_assoc,dot]
  have f : dot Z (u₀ • B) = u₀ * dot Z B := by rw [dot,Matrix.mul_smul,tr_smul,dot]
  rw [← c,f,← sub_eq_zero]
  apply linear_vanish (b := payoff S T (Z*B) V - u₀*tr (Z*B*Zᴴ))
  intro t
  have e := k.perturb (1+t • Z)
  rw [norm_shift B k.star,k.normalized g,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
    payoff_shift S T B V k.valid a.posSemidef.isHermitian.eq] at e
  linarith only [e]

/-- Deduce the operator stationarity identity by nondegeneracy (eq:Euler). -/
theorem stationary (a : 0 ≤ T) (g : 0 < u₀) : G₁*B = u₀ • B := by
  apply sub_eq_zero.mp
  apply Optimize.frobenius_zero
  have z := k.stationary_pair a g (G₁*B-u₀ • B)
  rw [sqF,dot,Matrix.mul_sub,tr_sub]
  exact sub_eq_zero.mpr z

#print axioms stationary
end Choice
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
