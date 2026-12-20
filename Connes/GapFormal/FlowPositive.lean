import Connes.GapFormal.FlowChoice

/-! Homogeneous form of the positive tests in costflow.tex eq:variational. -/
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

/-- The penalty multiplier is positive (eq:variational). -/
lemma lam_pos : 0 < lam := by norm_num [lam]

namespace Choice
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
include k

/-- The maximizing input is Hermitian (eq:variational). -/
lemma star : Bᴴ = B := k.pos.posSemidef.isHermitian.eq

/-- The maximum payoff is nonnegative (eq:variational). -/
lemma nonneg : 0 ≤ payoff S T B V := by
  have m := k.best 0 le_rfl (by simp [tr]) _ zero_valid
  rwa [zero_payoff] at m

/-- Compare any positive test with the optimum using squared trace scaling (eq:variational). -/
theorem test {Y : Op ι} (p : 0 ≤ Y) {W : Action F ι} (w : Valid W) :
    payoff S T Y W ≤ payoff S T B V * (tr Y)^2 := by
  rcases (positive p).eq_or_lt with a|a
  · rw [zero_mass p a.symm,zero_payoff]
    exact mul_nonneg k.nonneg (sq_nonneg _)
  have m := k.best ((tr Y)⁻¹ • Y) (smul_nonneg (by positivity) p)
    (by rw [tr_smul,inv_mul_cancel₀ a.ne']) W w
  rwa [payoff_scale,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < tr Y ^ 2),mul_comm (tr Y ^ 2)] at m

/-- A positive maximum requires unit trace at the maximizing input (eq:variational). -/
lemma normalized (g : 0 < payoff S T B V) : tr B = 1 := by
  have e : 1 ≤ tr B ^ 2 := le_of_mul_le_mul_left
    (by simpa only [mul_one] using k.test k.pos k.valid) g
  exact k.mass.antisymm (by nlinarith [positive k.pos])

#print axioms test
#print axioms normalized
end Choice
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
