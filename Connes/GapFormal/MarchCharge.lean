import Connes.GapFormal.MarchJoint

/-! costshift.tex. Joint accounting for the wrong question and the signed deviation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

/-- Signed action minus the corresponding reference midpoint action (sec:freegame). -/
def deviation (k : V) :=
  (signed K J z.1 k - sign K z.1 z.2 k • center J z) *ᵥ v

omit [Fintype Q] in
/-- Bound the combined wrong-question and sign charge on a single outcome (sec:freegame). -/
lemma charge_one (a : Z) :
    4 * (if a.1 = z.1 then (0 : ℝ) else 1) + 4*(U V).E (fun k =>
        (coeff K z.1 k a - sign K z.1 z.2 k * mid z a)^2) ≤
      5*(if a = z then 0 else 1) := by
  by_cases h : a = z
  · subst a
    simp [coeff,mid,Draw.const]
  by_cases hq : a.1 = z.1
  · simp only [coeff,mid,if_pos hq,if_neg h]
    linarith only [sign_mid K z.1 a.2 z.2]
  simp only [coeff,mid,if_neg hq,if_neg h,zero_sub,neg_sq,mul_pow,sign_sq,Draw.const]
  norm_num

/-- Charge both deviations to five times the mass outside the reference outcome (sec:freegame). -/
lemma charge :
    4*other (group J Prod.fst) v z.1 +
    4*(U V).E (fun k => N₂ (deviation K J v z k)) ≤ 5*other J v z := by
  simp only [deviation,signed,center,← diag_scale,← diag_sub,diag_sq]
  rw [missed,other,Draw.sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have h := mul_le_mul_of_nonneg_right (charge_one K z a) (sq_nonnegative (J.E a *ᵥ v))
  rw [Draw.scale']
  simpa only [add_mul,mul_assoc,ite_mul,zero_mul,one_mul] using h

#print axioms charge
end MIPStar.GapFormal.ScalePrice.Travel
