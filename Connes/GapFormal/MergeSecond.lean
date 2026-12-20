import Connes.GapFormal.PinchedTest

/-! Dinur/paper/costshort.tex eq:merged and costreuse.tex. At fixed norm
coefficient, averaging the second compression gives an exact factor. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (P : Projectors A ι) (M : POVM B ι) (u : ι → ℂ)

/-- Seven-bit leakage costs at most one minus the uniform atom times the input energy
(eq:merged). -/
theorem leak_cap (N : POVM Seven ι) :
    leak P N u ≤ (1-chi)*N₂ u := by
  have h : 0 ≤ ∑ d, N₂ (HS.pinch P (N.E d) *ᵥ u - chi • u) :=
    sum_nonneg fun _ _ => sq_nonnegative _
  simp only [sq_sub,sq_scale,ip_smul_r,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,← ip_sum_left,total,
    ip_self] at h
  unfold leak
  norm_num only [chi] at *
  linarith only [h]

/-- Grouping the POVM before pinching groups the individual pinched outputs (eq:merged). -/
lemma gather_pinched (k : FunctionSet B) (d : Seven) :
    HS.pinch P ((localPOVM M k).E d) *ᵥ u =
    gather k (fun y => HS.pinch P (M.E y) *ᵥ u) d := by
  simp only [localPOVM,BridgeJoin.group,← pinch_sum,sum_mulVec,gather]
  apply sum_congr rfl
  intro y _
  split <;> simp [HS.pinch]

/-- At a fixed shared key the second compression multiplies leakage by one minus the collision
rate (eq:merged). -/
theorem second_leak (m : Masks B) (a : Nine) :
    (m.atKey a).E (fun k => leak P (localPOVM M k) u) = (1-chi)*leak P M u := by
  simp only [leak,gather_pinched,Draw.sub,Draw.const,second,total]
  ring

#print axioms leak_cap
#print axioms second_leak
end Leakage
end MIPStar.GapFormal.ScalePrice
