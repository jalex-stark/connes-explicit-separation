import Connes.GapFormal.WordPowers

/-! Dinur/paper/costramp.tex, costgrove.tex. Retain the product
of means for the successful prediction and discard the other branches. -/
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

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

variable (j : ℕ) (a : A)
local notation "M₀" => (prediction S f a)

omit [Fintype A] in
/-- Insert the matching prediction into a positive mean sandwich (sec:ramp). -/
lemma predict_insert {X : Op ι} (h : 0 ≤ X) :
    M₀*X*M₀ ≤ L S X := by
  refine (weighted_jensen (Pts) (matchAt S f a)
    (fun z => mean_star S z (f a z)) h).trans ?_
  refine m_mono _ fun z => ?_
  exact single_le_sum (f:=fun i => (S.M z).E i * X * (S.M z).E i)
    (fun i _ => self_nn h (mean_star S z i)) (mem_univ (f a z))

/-- Repeated prediction sandwiches are bounded by the iterated mean channel (sec:ramp). -/
lemma repeated_insert :
    M₀^j*m.N*M₀^j ≤ repeatL S j m.N := by
  induction j with
  | zero => rw [pow_zero,Matrix.one_mul,Matrix.mul_one,rep_zero]
  | succ j ih =>
    rw [next]
    have g := predict_insert (S:=S) (f:=f) a (rep_pos S j _ m.N_pos)
    refine le_trans ?_ (le_trans (sandwich_le ih
      (prediction_pos S f a).posSemidef.isHermitian.eq) g)
    rw [pow_succ']
    conv_lhs => rhs; rw [← pow_succ',pow_succ]
    simp only [Matrix.mul_assoc,le_refl]

/-- The iterated residual costs at most a linear multiple of prediction failure (sec:ramp). -/
theorem survival (pos : 0 < j) :
    repeatL S j m.W ≤ (1+2*(j:ℝ)) • missLabel S f a := by
  have c : M₀^j*m.W*M₀^j ≤ missLabel S f a := by
    cases j with
    | zero => omega
    | succ k => exact full_compression k m a
  have b := power_loss (prediction_pos S f a) (j+j)
  rw [pow_add,Nat.cast_add] at b
  rw [Player.W,rep_sub]
  refine (sub_le_sub (rep_le S j) (repeated_insert m j a)).trans ?_
  rw [Player.W,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at c
  rw [two_mul,add_smul,one_smul]
  unfold missLabel at c ⊢
  refine (le_of_eq ?_).trans (add_le_add c b)
  abel

/-- Evaluate the surviving residual against the successful labels (sec:ramp). -/
theorem survive_cost (pos : 0 < j) :
    pair v m.good (repeatL R j n.W) ≤ (1+2*(j:ℝ))*badPred v m R := by
  rw [Player.good,pair_sum_l,badPred,Finset.mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [← pair_smul_r]
  exact pair_le_r v (m.success_pos g) (survival n j g pos)

#print axioms survival
#print axioms survive_cost
end Grove
end MIPStar.GapFormal.ScalePrice
