import Connes.GapFormal.GroveDesign

/-! Dinur/paper/costgrove.tex eq:largeractive. The U and E
stack factors before acting on the shared vector. -/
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

/-- Square root factor of a label effect (eq:largeractive). -/
def U (a : A) := root (m.t1_pos a)
/-- Factor of a successful effect after applying the dual (eq:largeractive). -/
def E (a : A) := m.U a * m.Z

/-- The unweighted factor has Gram matrix equal to the label effect (eq:largeractive). -/
lemma gram_U (a : A) : Bridge.gram (m.U a) = m.T₁ a := by
  rw [Bridge.gram,U,root_star,root_sq]

/-- The weighted factor has Gram matrix equal to label success (eq:largeractive). -/
lemma gram_E (a : A) : Bridge.gram (m.E a) = m.success a := by
  rw [Bridge.gram,E,conjTranspose_mul,Z_herm,← Matrix.mul_assoc,
    Matrix.mul_assoc _ ((m.U a)ᴴ)]
  have h := m.gram_U a
  unfold Bridge.gram at h
  rw [h,success]

/-- Slackness identifies multiplication by the prediction with the weighted factor
(eq:largeractive). -/
lemma U_mean (a : A) : m.U a * prediction S f a = m.E a := (m.label_action a).symm

/-- Squared dual deficit is bounded by physical failure (eq:largeractive). -/
lemma H_failure : m.H^2 ≤ m.failure := by
  have e := sq_contr m.Z_pos m.Z_le
  have a := (show m.good ≤ m.Z^2 from (le_add_of_nonneg_right
    (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) m.t0_pos)).trans_eq m.square.symm).trans e
  rw [failure,H,pow_two,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  rw [pow_two] at e
  exact sub_le_sub (sub_le_sub le_rfl a) (sub_nonneg.mpr e) |>.trans_eq (sub_zero _)

/-- Physical failure controls the sum of squared factor changes (eq:largeractive). -/
lemma gram_move :
    ∑ a, Bridge.gram (m.U a-m.E a) ≤ m.failure := by
  have e (a) : Bridge.gram (m.U a-m.E a) = m.H * m.T₁ a * m.H := by
    have k : m.U a-m.E a = m.U a * m.H := by rw [H,Matrix.mul_sub,Matrix.mul_one]; rfl
    rw [k,Bridge.gram,conjTranspose_mul,m.H_pos.posSemidef.isHermitian.eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ ((m.U a)ᴴ)]
    exact congrArg (fun X => m.H * X * m.H) (m.gram_U a)
  simp only [e,← Matrix.sum_mul,← Matrix.mul_sum,m.sumT]
  exact (sandwich_le m.P_le m.H_pos.posSemidef.isHermitian.eq).trans
    (by rw [Matrix.mul_one,← pow_two]; exact m.H_failure)

end Player
#print axioms Player.gram_E
#print axioms Player.gram_move
end Grove
end MIPStar.GapFormal.ScalePrice
