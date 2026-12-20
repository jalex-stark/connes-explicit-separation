import Connes.GapFormal.FactorFour

/-! Dinur/paper/costgrove.tex. The successful and failure cases
in the estimate for N ℒ(W) N on the opposite side. -/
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

variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))
namespace Player
variable (m : Player S f)

/-- Insert the matching prediction on both sides of the retained effect (sec:grove). -/
lemma insert (a : A) :
    prediction S f a * m.N * prediction S f a ≤ L S m.N := by
  refine (weighted_jensen (Pts) (matchAt S f a)
    (fun z => mean_star S z (f a z)) m.N_pos).trans ?_
  refine m_mono _ fun z => ?_
  exact single_le_sum (f:=fun i => (S.M z).E i * m.N * (S.M z).E i)
    (fun i _ => self_nn m.N_pos (mean_star S z i)) (mem_univ (f a z))

/-- Bound the mean channel applied to the residual by the failure quadratic (sec:grove). -/
lemma action (a : A) : L S m.W ≤ quadratic (missLabel S f a) := by
  rw [W,L_sub]
  refine (sub_le_sub (L_upper S) (m.insert a)).trans ?_
  have e := m.compression a
  unfold W missLabel at e
  rw [Matrix.mul_sub (prediction S f a),Matrix.mul_one,Matrix.sub_mul,
    Matrix.sub_mul,Matrix.one_mul] at e
  rw [quadratic,missLabel,pow_two,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  refine sub_nonneg.mp ?_
  exact (sub_nonneg.mpr e).trans_eq (by module)

/-- Charge the compressed residual action to four times the label failure (sec:grove). -/
theorem paid_success (a : A) :
    m.N*L S m.W*m.N ≤ (4:ℝ) • missLabel S f a := by
  refine (sandwich_le (m.action a) m.N_pos.posSemidef.isHermitian.eq).trans ?_
  have g := four (m.H_pos.trans (m.H_le a)) m.W_pos
    (m.W_failure.trans (m.stop.trans (smul_le_smul_of_nonneg_left (m.H_le a) (by norm_num))))
  rwa [W,sub_sub_cancel] at g

/-- Bound the compressed residual action by total physical success (sec:grove). -/
theorem paid_failure : m.N*L S m.W*m.N ≤ m.good := by
  have g := (L_mono S m.W_le).trans (L_upper S)
  refine (sandwich_le g m.N_pos.posSemidef.isHermitian.eq).trans ?_
  rw [Matrix.mul_one,← pow_two]
  exact m.N_square

end Player
#print axioms Player.paid_success
#print axioms Player.paid_failure
end Grove
end MIPStar.GapFormal.ScalePrice
