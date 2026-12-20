import Connes.GapFormal.GrovePlayer

/-! Dinur/paper/costdecode.tex sec:label, completion of the
successful decoder effects. The discarded mass pays for C. -/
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

/-- Each success contribution is positive (sec:label). -/
lemma success_pos (a : A) : 0 ≤ m.success a := self_nn (m.t1_pos a) m.Z_herm

/-- Total success is positive (sec:label). -/
lemma good_pos : 0 ≤ m.good := sum_nonneg fun a _ => m.success_pos a

/-- The successful effects leave room for the full primary variance (sec:label). -/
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

/-- The primary variance is positive (sec:label). -/
lemma primary_pos (S : Scan F ι) : 0 ≤ Channel.variance (primary S) :=
  sub_nonneg.mpr (mix_le (Pts).pos (Pts).total _ (mean_sq S))

/-- Success is bounded by the identity (sec:label). -/
lemma good_le : m.good ≤ 1 := m.good_cap.trans (sub_le_self _ (primary_pos S))

/-- Physical failure is positive (sec:label). -/
lemma failure_pos : 0 ≤ m.failure := sub_nonneg.mpr m.good_le
/-- Physical failure is bounded by the identity (sec:label). -/
lemma failure_le : m.failure ≤ 1 := sub_le_self _ m.good_pos

/-- The promised state-independent decoder with a single failure symbol (sec:label). -/
def measurement : POVM (Option A) ι where
  E a := a.elim m.failure m.success
  posSemidef a := by
    cases a
    · exact m.failure_pos.posSemidef
    · exact (m.success_pos _).posSemidef
  sum_eq_one := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ m.good

/-- Write success as the sandwich of the total label effect by the dual (sec:label). -/
lemma good_eq : m.good = m.Z * m.P * m.Z := by
  rw [← m.sumT,Matrix.mul_sum,Matrix.sum_mul]
  rfl

/-- The dual also acts by one half to the left of the fallback (sec:label). -/
lemma left_action : m.Z*m.T₀ = (1/2:ℝ) • m.T₀ := by
  have h := congrArg Matrix.conjTranspose m.fallback_action
  simpa only [conjTranspose_mul,conjTranspose_smul,star_trivial,m.Z_herm,
    m.t0_pos.posSemidef.isHermitian.eq] using h

/-- Split the dual square into success and a quarter of the fallback (sec:label). -/
theorem square : m.Z^2 = m.good + (1/4:ℝ) • m.T₀ := by
  rw [good_eq,P,Matrix.mul_sub,Matrix.mul_one,left_action,Matrix.sub_mul,
    Matrix.smul_mul,fallback_action,pow_two]
  module

end Player
#print axioms Player.good_cap
#print axioms Player.measurement
#print axioms Player.square
end Grove
end MIPStar.GapFormal.ScalePrice
