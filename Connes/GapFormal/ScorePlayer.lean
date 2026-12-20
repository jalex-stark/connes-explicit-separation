import Connes.GapFormal.ScoreAffine

/-! costscore.tex eq:score. Retain only the predicted effect in the mean channel. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 660000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Score
open Fee Bill BridgeLift

variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))


variable (k : A)

/-- The successful effect covers twice the dual minus the identity (eq:score). -/
lemma fallback_bound : (2:ℝ) • m.Z - 1 ≤ m.good := by
  let r : ℝ → ℝ := (2:ℝ) • id - 1
  have g : m.part r ≤ m.part (id^2) := by
    apply m.part_le
    intro z _ _
    change 2*z-1 ≤ z^2
    linarith only [sq_nonneg (z-1)]
  have c := m.decomp r
  rw [show r (1/2) = 0 by change (2:ℝ)*(1/2)-1=0; norm_num,zero_smul,zero_add] at c
  rw [c,m.part_good] at g
  simpa only [r,map_sub,map_smul,map_one,fc_id] using g

omit [Fintype A] in
/-- Insert the effect of a chosen prediction into the mean channel (eq:score). -/
lemma retain {X : Op ι} (p : 0 ≤ X) :
    prediction S f k * X * prediction S f k ≤ L S X := by
  refine (weighted_jensen (Pts) (matchAt S f k) (fun z => mean_star S z (f k z)) p).trans ?_
  refine m_mono _ fun z => ?_
  exact single_le_sum (f:=fun j => (S.M z).E j * X * (S.M z).E j)
    (fun i _ => self_nn p (mean_star S z i)) (mem_univ (f k z))

/-- The resolvent of success dominates the supporting line of a prediction (eq:score). -/
lemma resolvent_lower {v : ℝ} (p : 1/2 ≤ v) (q : v ≤ 1) :
    fc (prediction_pos S f k) (bar v) ≤ resol S m.good := by
  apply compare _ (prediction_cap S f k) p q (resol_star S m.good_pos.posSemidef.isHermitian.eq)
  have g : prediction S f k ≤ m.Z := m.lower (some k)
  have r := sub_le_sub (smul_le_smul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2))
    (le_refl (1 : Op ι))
  refine (add_le_add (r.trans (fallback_bound m))
    (smul_le_smul_of_nonneg_left (retain (f:=f) k (resol_pos S m.good_pos))
      alpha_pos.le)).trans_eq ?_
  exact (sub_eq_iff_eq_add.mp (step_resol S m.good)).symm

#print axioms fallback_bound
#print axioms resolvent_lower
end Score
end Grove
end MIPStar.GapFormal.ScalePrice
