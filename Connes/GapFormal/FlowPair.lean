import Connes.GapFormal.FlowExcess

/-! costflow.tex eq:cubicgain and costreuse.tex.
The Euler identity tested against a positive price or penalty. -/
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


omit [DecidableEq ι] in
/-- Interchange the two trace orders under the stated symmetry conditions (eq:cubicgain). -/
lemma tr_flip {X Y Z : Op ι} (x : Xᴴ = X) (y : Yᴴ = Y) (z : Zᴴ = Z) :
    tr (X*(Y*Z)) = tr (X*(Z*Y)) := by
  rw [← star_tr (X*(Y*Z)),conjTranspose_mul,conjTranspose_mul,x,y,z,rotate]

omit [DecidableEq ι] in
/-- The square of a Hermitian operator is positive (eq:cubicgain). -/
lemma square_pos {X : Op ι} (h : Xᴴ = X) : 0 ≤ X*X := by
  simpa only [h] using gram_nn X

include k in
/-- Test the Euler identity against a commuting weight (eq:cubicgain). -/
theorem Choice.pair (a : 0 ≤ T) (g : 0 < u₀) {P : Op ι} (p : 0 ≤ P) :
    tr (P*((1-T)*(B*B))) = u₀*tr (P*B) +
      lam/2*(tr (P*(B*B - D S (B*B))) + tr (P*gamma S B V)) := by
  have e := congrArg (fun Y : Op ι => tr (P*Y)) (k.euler a g)
  dsimp only at e
  have b : (B*B)ᴴ = B*B := by rw [conjTranspose_mul,k.star]
  have t : (1-T)ᴴ = 1-T := by rw [conjTranspose_sub,conjTranspose_one,a.posSemidef.isHermitian.eq]
  simp only [Matrix.mul_add,Matrix.mul_smul,tr_add,tr_smul,
    tr_flip p.posSemidef.isHermitian.eq b t] at e
  linarith only [e]

/-- Recover the original charge from the discounted price operator (eq:cubicgain). -/
lemma price_identity (S : Scan F ι) (K : Op ι) :
    f₀ • Ramp.priceOp S K - (lam/2) • L S (Ramp.priceOp S K) = K := by
  have h := congrArg (fun X : Op ι => f₀ • X)
    (show step S (Ramp.priceOp S K) = (1/f₀) • K by
      rw [Ramp.price_eq,map_smul,step_resol])
  dsimp only at h
  rw [step_eq,smul_sub,smul_smul,smul_smul,
    show f₀*α = lam/2 by norm_num [f₀,α,ν,Fee.d,lam,β],
    show f₀*(1/f₀) = 1 by norm_num [f₀,lam,β],one_smul] at h
  exact h

#print axioms Choice.pair
#print axioms price_identity
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
