import Connes.GapFormal.SandwichAverage

/-! Dinur/paper/costweighted.tex, following eq:bothC. Complete a
square in all letter blocks. At the identity this retains the opposite
variance. At the mean it bounds the averaged channel from below. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

variable (R : View F ι) (X B : Op ι)

/-- Primary operator commuting with every operator that commutes with the original primary
projections (eq:bothC). -/
def Local (Y : Op ι) := ∀ Z, side S Z → Commute Y Z

/-- Expand one weighted square using commutation with the remote coefficient (eq:bothC). -/
lemma one_block {H Z : Op ι} (hh : Hᴴ = H) (hz : Zᴴ = Z)
    (hc : Commute Z H) (hx : Commute X Z) :
    (H-Z*B)ᴴ*X*(H-Z*B) = H*X*H-H*Z*X*B-Bᴴ*X*(H*Z)+Bᴴ*X*Z^2*B := by
  have e : Z*X = X*Z := hx.symm.eq
  rw [conjTranspose_sub,conjTranspose_mul,hh,hz,pow_two]
  simp only [Matrix.sub_mul,Matrix.mul_sub]
  have h₁ : H*X*(Z*B) = H*Z*X*B := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc H X Z,hx.eq,← Matrix.mul_assoc]
  have h₂ : Bᴴ*Z*X*H = Bᴴ*X*(H*Z) := by
    rw [Matrix.mul_assoc Bᴴ Z X,e,← Matrix.mul_assoc,Matrix.mul_assoc,hc.eq]
  have h₃ : Bᴴ*Z*X*(Z*B) = Bᴴ*X*(Z*Z)*B := by
    rw [Matrix.mul_assoc Bᴴ Z X,e]; simp only [Matrix.mul_assoc]
  rw [h₁,h₂,h₃]
  abel

variable (v : Valid S R) (h : Local S X) (hx : 0 ≤ X)
include v h hx

/-- Sum the positive squares over points and letters (eq:bothC). -/
lemma sum_square :
    0 ≤ L S X - valueOp S R * X * B - Bᴴ * X * valueOp S R +
      Bᴴ * X * (1-variance R) * B := by
  have e : 0 ≤ mix (Pts).w (fun z => ∑ a,
      ((S.M z).E a-R z a*B)ᴴ*X*((S.M z).E a-R z a*B)) := by
    exact mix_nn (Pts).pos _ fun z => sum_nonneg fun a _ => sand_nn hx _
  have he (z a) := one_block X B (mean_star S z a) (v.herm z a)
    (mean_comm S (v.remote z a) z a) (h _ (v.remote z a))
  simp only [he,sum_add_distrib,sum_sub_distrib,← Matrix.mul_sum,← Matrix.sum_mul,
    m_add,m_sub,m_left,m_right] at e
  unfold L valueOp variance
  rw [sub_sub_cancel]
  exact e

/-- Insert the identity in the square to retain the variance term (eq:bothC). -/
theorem retained :
    valueOp S R * X + X * valueOp S R - X + X * variance R ≤ L S X := by
  have e := sum_square S R X 1 v h hx
  rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,
    Matrix.mul_sub,Matrix.mul_one] at e
  exact sub_nonneg.mp (by convert e using 1; abel)

/-- Bound an agreement sandwich by the primary measurement channel (eq:bothC). -/
theorem insertion :
    valueOp S R * X * valueOp S R ≤ L S X := by
  have e := sum_square S R X (valueOp S R) v h hx
  rw [v.value_star,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at e
  have hp := self_nn ((h _ v.var_remote).mul_nonneg hx v.var_pos) v.value_star
  rw [← Matrix.mul_assoc _ X] at hp
  exact sub_nonneg.mp (by convert add_nonneg e hp using 1; abel)

#print axioms insertion
#print axioms sum_square
#print axioms retained
end Channel
end MIPStar.GapFormal.ScalePrice
