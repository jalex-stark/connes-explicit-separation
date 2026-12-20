import Connes.GapFormal.PositiveMean

/-! Dinur/paper/costdecode.tex, the fallback version of sec:label.
The prediction map is supplied by the legal line alphabet later. -/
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

variable [Nonempty F] (S : Scan F ι) (f : A → Point F → F)
local notation "Pts" => (Draw.uniform (Point F))

/-- Point effect matching the prediction of a candidate label (sec:label). -/
def matchAt (a : A) (z : Point F) := (S.M z).E (f a z)
/-- Average prediction effect of a label (sec:label). -/
def prediction (a : A) := mix (Pts).w (matchAt S f a)
/-- Failure effect of the label prediction (sec:label). -/
def missLabel (a : A) := 1 - prediction S f a

/-- The auxiliary outcome earns one half of the identity (sec:label). -/
def reward : Option A → Op ι
  | none => (1/2:ℝ) • 1
  | some a => prediction S f a

omit [Fintype A] in
/-- Every prediction effect is positive (sec:label). -/
lemma prediction_pos (a : A) : 0 ≤ prediction S f a :=
  mix_nn (Pts).pos _ fun z => mean_pos S z (f a z)

omit [Fintype A] in
/-- Every prediction effect is bounded by the identity (sec:label). -/
lemma prediction_cap (a : A) : prediction S f a ≤ 1 :=
  (m_mono (Pts) (R:=matchAt S f a) (S:=fun _ => (1:Op ι))
    fun z => mean_le S z (f a z)).trans_eq (m_const _ _)

/-- Optimal measurement and dual for prediction with a fallback (sec:label). -/
structure Player extends Optimize.Solution (reward S f)

/-- The optimization with fallback has a solution (sec:label). -/
theorem exists_player : Nonempty (Player S f) := by
  have h : ∀ a, 0 ≤ reward S f a := by
    rintro (_ | a)
    · exact smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one
    · exact prediction_pos S f a
  exact (Optimize.solve _ h).map fun x => ⟨x⟩

namespace Player
variable {S f} (m : Player S f)

/-- Effect assigned to the fallback outcome (sec:label). -/
def T₀ := m.T.E none
/-- Effect assigned to a particular label (sec:label). -/
def T₁ (a : A) := m.T.E (some a)
/-- Total effect of all ordinary labels (sec:label). -/
def P := 1 - m.T₀
/-- Complement of the dual operator (sec:label). -/
def H := 1 - m.Z
/-- Success contribution of a label weighted by the dual (sec:label). -/
def success (a : A) := m.Z*m.T₁ a*m.Z
/-- Sum of the label success contributions (sec:label). -/
def good := ∑ a, m.success a
/-- Complement of the total success (sec:label). -/
def failure := 1 - m.good

/-- The fallback forces the dual above half the identity (sec:label). -/
lemma fallback : (1/2:ℝ) • (1:Op ι) ≤ m.Z := m.lower none
/-- The dual is positive (sec:label). -/
lemma Z_pos : 0 ≤ m.Z := (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one).trans m.fallback
/-- The dual is Hermitian (sec:label). -/
lemma Z_herm : m.Zᴴ = m.Z := m.Z_pos.posSemidef.isHermitian.eq
/-- The fallback effect is positive (sec:label). -/
lemma t0_pos : 0 ≤ m.T₀ := (m.T.posSemidef _).nonneg
/-- The effect for each label is positive (sec:label). -/
lemma t1_pos (a : A) : 0 ≤ m.T₁ a := (m.T.posSemidef _).nonneg

/-- The sum over labels is the complement of the fallback effect (sec:label). -/
lemma sumT : ∑ a, m.T₁ a = m.P := by
  have h := m.T.sum_eq_one
  rw [Fintype.sum_option,add_comm,← eq_sub_iff_add_eq] at h
  exact h

/-- The total label effect is positive (sec:label). -/
lemma P_pos : 0 ≤ m.P := m.sumT ▸ sum_nonneg fun a _ => m.t1_pos a
/-- The total label effect is at most the identity (sec:label). -/
lemma P_le : m.P ≤ 1 := sub_le_self _ m.t0_pos

/-- On the fallback effect the dual acts as half the identity (sec:label). -/
lemma fallback_action : m.T₀*m.Z = (1/2:ℝ) • m.T₀ := by
  have h := m.toSolution.full none
  rw [reward,Matrix.mul_smul,Matrix.mul_one] at h
  exact h

/-- On a label square root the dual acts as the prediction (sec:label). -/
lemma label_action (a : A) :
    root (m.t1_pos a)*m.Z = root (m.t1_pos a)*prediction S f a := m.slack (some a)

/-- Write each success contribution using the prediction on both sides (sec:label). -/
lemma success_action (a : A) :
    m.success a = prediction S f a*m.T₁ a*prediction S f a := by
  have h : m.T₁ a*m.Z = m.T₁ a*prediction S f a := m.toSolution.full (some a)
  have k := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul,m.Z_herm,(m.t1_pos a).posSemidef.isHermitian.eq,
    (prediction_pos S f a).posSemidef.isHermitian.eq] at k
  rw [success,k,Matrix.mul_assoc,h,Matrix.mul_assoc]

end Player
#print axioms exists_player
#print axioms Player.success_action
end Grove
end MIPStar.GapFormal.ScalePrice
