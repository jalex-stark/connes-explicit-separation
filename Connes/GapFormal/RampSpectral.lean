import Connes.GapFormal.RampQuadrature
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! costscaleprice.tex. The spectral soft cutoff and the hard cutoff
together form a path, in arbitrary finite dimension. -/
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

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

variable {X : Op ι} (a : 0 ≤ X)

/-- The power cutoff J for X (sec:scaleprice). -/
def J (u : ℝ) := act a fun i => cut (eig a i) u

/-- Hard spectral cutoff paired with J (sec:scaleprice). -/
def hard (u : ℝ) := act a fun i => flag (root (eig a i)) u

/-- Continuous linear form of spectral diagonal evaluation (sec:scaleprice). -/
def actC : (ι → ℝ) →L[ℝ] Op ι := (act a).toLinearMap.toContinuousLinearMap

/-- The soft spectral cutoff is positive (sec:scaleprice). -/
lemma cut_nn (u : ℝ) : 0 ≤ J a u := by
  rw [← map_zero (act a)]
  exact act_mono a fun _ => wave_nn ..

/-- The soft cutoff is at most the identity (sec:scaleprice). -/
lemma cut_le (p : 0 ≤ u) : J a u ≤ 1 := by
  rw [← map_one (act a)]
  exact act_mono a fun i => wave_le (root_pos (eig_nonneg a i)) p

/-- The hard cutoff is positive (sec:scaleprice). -/
lemma hard_nn (u : ℝ) : 0 ≤ hard a u := by
  rw [← map_zero (act a)]
  apply act_mono a
  intro i
  simp only [Pi.zero_apply,flag]
  split <;> norm_num

/-- Differentiate the soft cutoff using its hard cutoff correction (sec:scaleprice). -/
lemma cut_d (p : 0 < u) (q : u < 1) :
    HasDerivWithinAt (J a) (speed u • (J a u-hard a u)) (Ioi u) u := by
  unfold J hard
  rw [← map_sub,← map_smul]
  apply (actC a).hasFDerivAt.comp_hasDerivWithinAt u
    (f := fun v i => cut (eig a i) v)
  apply hasDerivWithinAt_pi.mpr
  exact fun i => dw (root_pos (eig_nonneg a i)) p q

/-- The soft operator path is continuous (sec:scaleprice). -/
lemma cut_cont : Continuous (J a) := by
  apply (actC a).continuous.comp (f := fun v i => cut (eig a i) v)
  exact continuous_pi fun i => continuous_wave (root_pos (eig_nonneg a i))

/-- Continuity of all weighted coordinates gives continuity of the weighted operator
(sec:scaleprice). -/
lemma cut_w (f : ℝ → ℝ)
    (h : ∀ {y : ℝ}, 0 ≤ y → Continuous (fun u => f u * wave y u)) :
    Continuous (fun u => f u • J a u) := by
  unfold J
  simp_rw [← map_smul]
  apply (actC a).continuous.comp (f := fun v => f v • (fun i => cut (eig a i) v))
  exact continuous_pi fun i => h (root_pos (eig_nonneg a i))

/-- The soft and hard spectral cutoffs satisfy the path conditions (sec:scaleprice). -/
theorem path_J : Path (J a) (hard a) :=
  ⟨cut_cont a,cut_w a _ continuous_w,cut_w a _ continuous_r,cut_nn a,
    fun _ => cut_le a,hard_nn a,fun _ z => cut_d a z.1 z.2⟩

#print axioms path_J
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
