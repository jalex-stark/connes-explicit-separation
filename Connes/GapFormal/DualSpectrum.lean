import Connes.GapFormal.PositiveMean
import Connes.GapFormal.ViewInsertion

/-! Dinur/paper/costgrove.tex eq:larger. Spectral order in both
directions, including zeros. -/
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

section
open BridgeLift Unitary

variable {X : Op ι} (h : 0 ≤ X) (u v : ι → ℝ)

/-- Positivity in the eigenbasis forces every diagonal coordinate nonnegative. -/
lemma reflect_pos (k : 0 ≤ act h u) : 0 ≤ u := by
  have r := k.posSemidef
  change (conjStarAlgAut ℂ _ h.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ u))).PosSemidef at r
  rw [conjStarAlgAut_apply,isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff] at r
  exact fun i => Complex.zero_le_real.mp (r i)

/-- Reflect operator order back to coordinatewise order. -/
lemma reflect_le (k : act h u ≤ act h v) : u ≤ v := by
  rw [← sub_nonneg,← map_sub] at k
  exact sub_nonneg.mp (reflect_pos h _ k)

/-- An identity upper bound puts every eigenvalue below one. -/
lemma spectrum_upper (k : X ≤ 1) (i : ι) : eig h i ≤ 1 :=
  reflect_le h (eig h) 1 (by rw [act_eig,map_one]; exact k) i

/-- A scalar lower bound holds for every eigenvalue. -/
lemma spectrum_lower (c : ℝ) (k : c • (1:Op ι) ≤ X) (i : ι) : c ≤ eig h i := by
  simpa only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using
    reflect_le h (c • 1) (eig h) (by rw [map_smul,map_one,act_eig]; exact k) i

end

/-! Dinur/paper/costdecode.tex, the fallback version of sec:label.
The prediction map is supplied by the legal line alphabet later. -/
section
variable [Nonempty F] (S : Scan F ι) (f : A → Point F → F)
local notation "Pts" => (Draw.uniform (Point F))

/-- Point effect matching the prediction of a candidate label. -/
def matchAt (a : A) (z : Point F) := (S.M z).E (f a z)
/-- Average prediction effect of a label. -/
def prediction (a : A) := mix (Pts).w (matchAt S f a)
/-- Failure effect of the label prediction. -/
def missLabel (a : A) := 1 - prediction S f a

/-- The auxiliary outcome earns one half of the identity. -/
def reward : Option A → Op ι
  | none => (1/2:ℝ) • 1
  | some a => prediction S f a

omit [Fintype A] in
/-- Every prediction effect is positive. -/
lemma prediction_pos (a : A) : 0 ≤ prediction S f a :=
  mix_nn (Pts).pos _ fun z => mean_pos S z (f a z)

omit [Fintype A] in
/-- Every prediction effect is bounded by the identity. -/
lemma prediction_cap (a : A) : prediction S f a ≤ 1 :=
  (m_mono (Pts) (R:=matchAt S f a) (S:=fun _ => (1:Op ι))
    fun z => mean_le S z (f a z)).trans_eq (m_const _ _)

/-- Optimal measurement and dual for prediction with a fallback. -/
structure Player extends Optimize.Solution (reward S f)

/-- The optimization with fallback has a solution. -/
theorem exists_player : Nonempty (Player S f) := by
  have h : ∀ a, 0 ≤ reward S f a := by
    rintro (_ | a)
    · exact smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one
    · exact prediction_pos S f a
  exact (Optimize.solve _ h).map fun x => ⟨x⟩

namespace Player
variable {S f} (m : Player S f)

/-- Effect assigned to the fallback outcome. -/
def T₀ := m.T.E none
/-- Effect assigned to a particular label. -/
def T₁ (a : A) := m.T.E (some a)
/-- Total effect of all ordinary labels. -/
def P := 1 - m.T₀
/-- Complement of the dual operator. -/
def H := 1 - m.Z
/-- Success contribution of a label weighted by the dual. -/
def success (a : A) := m.Z*m.T₁ a*m.Z
/-- Sum of the label success contributions. -/
def good := ∑ a, m.success a
/-- Complement of the total success. -/
def failure := 1 - m.good

/-- The fallback forces the dual above half the identity. -/
lemma fallback : (1/2:ℝ) • (1:Op ι) ≤ m.Z := m.lower none
/-- The dual is positive. -/
lemma Z_pos : 0 ≤ m.Z := (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one).trans m.fallback
/-- The dual is Hermitian. -/
lemma Z_herm : m.Zᴴ = m.Z := m.Z_pos.posSemidef.isHermitian.eq
/-- The fallback effect is positive. -/
lemma t0_pos : 0 ≤ m.T₀ := (m.T.posSemidef _).nonneg
/-- The effect for each label is positive. -/
lemma t1_pos (a : A) : 0 ≤ m.T₁ a := (m.T.posSemidef _).nonneg

/-- The sum over labels is the complement of the fallback effect. -/
lemma sumT : ∑ a, m.T₁ a = m.P := by
  have h := m.T.sum_eq_one
  rw [Fintype.sum_option,add_comm,← eq_sub_iff_add_eq] at h
  exact h

/-- The total label effect is positive. -/
lemma P_pos : 0 ≤ m.P := m.sumT ▸ sum_nonneg fun a _ => m.t1_pos a
/-- The total label effect is at most the identity. -/
lemma P_le : m.P ≤ 1 := sub_le_self _ m.t0_pos

/-- On the fallback effect the dual acts as half the identity. -/
lemma fallback_action : m.T₀*m.Z = (1/2:ℝ) • m.T₀ := by
  have h := m.toSolution.full none
  rw [reward,Matrix.mul_smul,Matrix.mul_one] at h
  exact h

/-- On a label square root the dual acts as the prediction. -/
lemma label_action (a : A) :
    root (m.t1_pos a)*m.Z = root (m.t1_pos a)*prediction S f a := m.slack (some a)

/-- Write each success contribution using the prediction on both sides. -/
lemma success_action (a : A) :
    m.success a = prediction S f a*m.T₁ a*prediction S f a := by
  have h : m.T₁ a*m.Z = m.T₁ a*prediction S f a := m.toSolution.full (some a)
  have k := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul,m.Z_herm,(m.t1_pos a).posSemidef.isHermitian.eq,
    (prediction_pos S f a).posSemidef.isHermitian.eq] at k
  rw [success,k,Matrix.mul_assoc,h,Matrix.mul_assoc]

end Player

end

/-! Dinur/paper/costdecode.tex sec:label, completion of the
successful decoder effects. The discarded mass pays for C. -/
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))

namespace Player

variable (m : Player S f)

/-- Each success contribution is positive. -/
lemma success_pos (a : A) : 0 ≤ m.success a := self_nn (m.t1_pos a) m.Z_herm

/-- Total success is positive. -/
lemma good_pos : 0 ≤ m.good := sum_nonneg fun a _ => m.success_pos a

/-- The successful effects leave room for the full primary variance. -/
theorem good_cap : m.good ≤ 1 - Channel.variance (primary S) := by
  rw [Channel.variance,sub_sub_cancel]
  unfold good
  refine le_trans (b:=∑ a, mix (Pts).w fun z =>
    matchAt S f a z * m.T₁ a * matchAt S f a z) ?_ ?_
  · refine sum_le_sum fun a _ => ?_
    rw [m.success_action]
    exact weighted_jensen _ (matchAt S f a) (fun z => mean_star S z (f a z)) (m.t1_pos a)
  rw [← m_sum]
  refine m_mono _ fun z => ?_
  exact discard m.T₁ m.t1_pos (m.sumT.le.trans m.P_le)
    (S.M z).E (mean_star S z) (fun a => f a z)

/-- The primary variance is positive. -/
lemma primary_pos (S : Scan F ι) : 0 ≤ Channel.variance (primary S) :=
  sub_nonneg.mpr (mix_le (Pts).pos (Pts).total _ (mean_sq S))

/-- Success is bounded by the identity. -/
lemma good_le : m.good ≤ 1 := m.good_cap.trans (sub_le_self _ (primary_pos S))

/-- Physical failure is positive. -/
lemma failure_pos : 0 ≤ m.failure := sub_nonneg.mpr m.good_le
/-- Physical failure is bounded by the identity. -/
lemma failure_le : m.failure ≤ 1 := sub_le_self _ m.good_pos

/-- The promised state-independent decoder with a single failure symbol. -/
def measurement : POVM (Option A) ι where
  E a := a.elim m.failure m.success
  posSemidef a := by
    cases a
    · exact m.failure_pos.posSemidef
    · exact (m.success_pos _).posSemidef
  sum_eq_one := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ m.good

/-- Write success as the sandwich of the total label effect by the dual. -/
lemma good_eq : m.good = m.Z * m.P * m.Z := by
  rw [← m.sumT,Matrix.mul_sum,Matrix.sum_mul]
  rfl

/-- The dual also acts by one half to the left of the fallback. -/
lemma left_action : m.Z*m.T₀ = (1/2:ℝ) • m.T₀ := by
  have h := congrArg Matrix.conjTranspose m.fallback_action
  simpa only [conjTranspose_mul,conjTranspose_smul,star_trivial,m.Z_herm,
    m.t0_pos.posSemidef.isHermitian.eq] using h

/-- Split the dual square into success and a quarter of the fallback. -/
theorem square : m.Z^2 = m.good + (1/4:ℝ) • m.T₀ := by
  rw [good_eq,P,Matrix.mul_sub,Matrix.mul_one,left_action,Matrix.sub_mul,
    Matrix.smul_mul,fallback_action,pow_two]
  module

/-! Dinur/paper/costdecode.tex sec:label. The fallback can only
contribute on the one-half eigenspace, even for non-projective T. -/
open BridgeLift

/-- Difference of the dual and the fallback price. -/
def diff := m.Z - (1/2:ℝ) • (1:Op ι)

/-- The fallback effect annihilates this difference. -/
lemma kill : m.T₀ * m.diff = 0 := by
  rw [diff,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,m.fallback_action,sub_self]

/-- Bound the dual square after multiplying on both sides by the difference. -/
lemma cap_diff : m.diff*m.Z^2*m.diff ≤ m.diff*1*m.diff := by
  have h : m.diffᴴ = m.diff := (sub_nonneg.mpr m.fallback).posSemidef.isHermitian.eq
  rw [m.square,Matrix.mul_assoc,Matrix.add_mul,Matrix.smul_mul,m.kill,smul_zero,
    add_zero,← Matrix.mul_assoc]
  exact sandwich_le m.good_le h

/-- The fallback puts every dual eigenvalue above or at one half. -/
lemma eigen_lower (i : ι) : 1/2 ≤ eig m.Z_pos i :=
  spectrum_lower _ _ m.fallback _

/-- Every dual eigenvalue is at most one. -/
lemma eigen_upper (i : ι) : eig m.Z_pos i ≤ 1 := by
  let z := eig m.Z_pos
  let d := z - (1/2:ℝ) • (1:ι → ℝ)
  have p : act m.Z_pos (d*z^2*d) ≤ act m.Z_pos (d*1*d) := by
    simp only [d,z,map_mul,map_sub,map_pow,map_smul,map_one,act_eig]
    exact m.cap_diff
  have q := reflect_le _ _ _ p i
  change (z i-(1/2:ℝ)*1)*(z i)^2*(z i-1/2*1) ≤
    (z i-1/2*1)*1*(z i-1/2*1) at q
  change z i ≤ 1
  by_contra! e
  nlinarith only [q,mul_pos (show 0 < (z i-1/2)^2 by
    exact sq_pos_of_pos (by linarith)) (show 0 < (z i)^2-1 by nlinarith)]

/-- The dual is bounded by the identity. -/
theorem Z_le : m.Z ≤ 1 := by
  simpa only [act_eig,map_one] using act_mono m.Z_pos
    (show eig m.Z_pos ≤ 1 from m.eigen_upper)

/-- The complement of the dual is positive. -/
lemma H_pos : 0 ≤ m.H := sub_nonneg.mpr m.Z_le
/-- The complement is bounded by every label failure. -/
lemma H_le (a : A) : m.H ≤ missLabel S f a := sub_le_sub_left (m.lower (some a)) _

end Player

end Grove
end MIPStar.GapFormal.ScalePrice
