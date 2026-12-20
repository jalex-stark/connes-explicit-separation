import Connes.GapFormal.DecodeFail

/-! costrank.tex. Conditional failure and discrepancies of evaluated predictions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable (ρ : Reports F)
variable (g : Codes.Label F)


/-- The degree bound limits how often wrong reports can agree after evaluation (sec:directions). -/
lemma zeta_lower (q : Fintype.card F = 2^18) :
    (1-Grove.h)*tau ρ g ≤ (Pts).E (zeta ρ g) := by
  have k (w : Line F) : (1-Grove.h)*failure ρ g w ≤
      1 - (Par).E (fun t => (localLaw ρ w t).w (g.val (run w t))) := by
    have e := random_fibre (ρ w) (Par) readAt (small_collision q) (Codes.answer (some g) w)
    simp only [reads] at e
    unfold failure
    change _ ≤ 1 - (Par).E (fun t => ((ρ w).map (readAt t)).w (g.val (run w t)))
    linarith only [e]
  have i := incident (fun x w => (localLaw ρ w (x 0)).w (g.val x))
  simp only [param] at i
  have j := (Lns).mono k
  rw [Draw.scale,Draw.sub,Draw.const,← i] at j
  unfold zeta
  rw [Draw.sub,Draw.const]
  exact j

/-- Apply incidence to the variation of conditional line failure (sec:directions). -/
lemma fail_var [CharP F 2] (q : Fintype.card F = 2^18) :
    Moving.variance (Pts) (across (failure ρ g)) ≤ W.s₀*tau ρ g := by
  refine (across_var q (failure ρ g)).trans (mul_le_mul_of_nonneg_left ?_
    (by norm_num [W.s₀]))
  refine (sub_le_self _ (sq_nonneg _)).trans ((Lns).mono fun w => ?_)
  rw [pow_two]
  exact mul_le_of_le_one_right (fail_nn ρ g w) (fail_cap ρ g w)

/-- Bound mean absolute deviation of conditional failure by the incidence radius
(sec:directions). -/
lemma fail_deviation [CharP F 2] (q : Fintype.card F = 2^18) :
    (Pts).E (fun x => |across (failure ρ g) x - tau ρ g|) ≤ radius := by
  have k := sub_nonneg.mp (variance_pos (Pts) (fun x => |across (failure ρ g) x - tau ρ g|))
  simp only [sq_abs] at k
  apply le_of_sq_le_sq _ rad_ok.1.le
  refine k.trans ?_
  have i := dist_moment (Pts) (across (failure ρ g))
  rw [across_mean] at i
  rw [tau,i]
  have e := fail_var ρ g q
  unfold Moving.variance at e
  rw [across_mean] at e
  exact e.trans ((mul_le_of_le_one_right (by norm_num [W.s₀]) (tau_cap ρ g)).trans rad_ok.2)

#print axioms zeta_lower
#print axioms fail_deviation
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
