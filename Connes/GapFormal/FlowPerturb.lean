import Connes.GapFormal.FlowPolar

/-! Arbitrary left tests at a joint maximum in costflow.tex. -/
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

variable {Y : Op ι} (p : Polar Y) (V : Action F ι)

/-- Polar reduction does not increase the discrepancy cost (sec:flow). -/
lemma compress_effort : effort S p.X (compressAll p V) ≤ effort S Yᴴ V := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro x l i
  refine le_trans (le_of_eq ?_) (HS.right (co_contract p) (errorAt S Yᴴ V x l i))
  rw [errorAt,errorAt,compressAll,p.press,Matrix.sub_mul,Matrix.mul_assoc _ Yᴴ,recover]

/-- Reducing to the positive polar factor does not lower the payoff (sec:flow). -/
lemma compress_payoff (T : Op ι) :
    payoff S T Yᴴ V ≤ payoff S T p.X (compressAll p V) := by
  rw [payoff,payoff,p.star,p.gram,conjTranspose_conjTranspose]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (compress_effort S p V) lam_pos.le) _

variable {S} {B T : Op ι} {W : Action F ι}

/-- Bound the trace of the polar factor under an arbitrary left perturbation (sec:flow). -/
lemma polar_mass (b : 0 ≤ B) (m : tr B ≤ 1) (Z : Op ι) (p : Polar (Z*B)ᴴ) :
    (tr p.X)^2 ≤ tr (Z*B*Zᴴ) := by
  have e := HS.cs ((Z*root b)ᴴ) (root b*p.V)
  have a : dot ((Z*root b)ᴴ) (root b*p.V) = tr p.X := by
    rw [dot,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Z,root_sq]
    have h := recover p
    rw [conjTranspose_conjTranspose] at h
    rw [h]
  have c : sqF (Z*root b)ᴴ = tr (Z*B*Zᴴ) := by
    rw [sqF,dot,conjTranspose_conjTranspose,conjTranspose_mul,root_star,
      ← Matrix.mul_assoc,Matrix.mul_assoc Z,root_sq]
  have d : sqF (root b*p.V) ≤ 1 := by
    refine (HS.right (co_contract p) _).trans ?_
    rw [sqF,dot,root_star,root_sq]
    exact m
  rw [← a]
  exact e.trans ((mul_le_of_le_one_right (sqF_nn _) d).trans_eq c)

/-- This form includes the normalizing trace loss of a left perturbation (sec:flow). -/
theorem Choice.perturb (k : Choice S T B W) (Z : Op ι) :
    payoff S T (Z*B) W ≤ payoff S T B W * tr (Z*B*Zᴴ) := by
  let p := polar (Z*B)ᴴ
  have d := compress_payoff S p W T
  rw [conjTranspose_conjTranspose] at d
  exact d.trans ((k.test p.pos (compress_valid p k.valid)).trans
    (mul_le_mul_of_nonneg_left (polar_mass k.pos k.mass Z p) k.nonneg))

#print axioms compress_effort
#print axioms Choice.perturb
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
