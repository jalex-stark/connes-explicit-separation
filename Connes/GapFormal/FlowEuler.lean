import Connes.GapFormal.FlowSymmetric

/-! The operator Euler identity in costflow.tex eq:Euler. -/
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

local notation "R₁" => (B*B - D S (B*B) + gamma S B V)

include k in
/-- Express the operator Euler equation using the discrepancy and pinching terms (eq:Euler). -/
theorem Choice.euler (a : 0 ≤ T) (g : 0 < u₀) :
    (1-T)*(B*B)+(B*B)*(1-T) = (2*u₀) • B + lam • R₁ := by
  have e := congrArg (fun X : Op ι => X + Xᴴ) (k.stationary a g)
  dsimp only [gradient] at e
  rw [Matrix.sub_mul,Matrix.smul_mul,conjTranspose_sub,conjTranspose_smul,
    star_trivial,conjTranspose_mul,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,
    a.posSemidef.isHermitian.eq,k.star,conjTranspose_smul,star_trivial,k.star,
    Matrix.mul_assoc (1-T) B B,← Matrix.mul_assoc B B (1-T)] at e
  rw [sub_add_sub_comm,← smul_add,residue_two S B V k.valid k.star,smul_smul,
    div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  rw [sub_eq_iff_eq_add] at e
  rw [e,← add_smul,← two_mul]

#print axioms Choice.euler
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
