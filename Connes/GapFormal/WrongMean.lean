import Connes.GapFormal.LeakCharge
import Connes.GapFormal.OutsideError

/-! Dinur/paper/costweighted.tex eq:jointM. On a fixed batch report
the negative cross term is the squared norm of the mean wrong projection. -/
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

variable [DecidableEq ι] (p : Draw A) (P : A → Projectors Seven ι) (a : A → Seven)
  (u : ι → ℂ)

/-- Projection reporting the designated value at an index (eq:jointM). -/
def right (x : A) := (P x).E (a x)
/-- Projection onto any other value (eq:jointM). -/
def wrong (x : A) := 1 - right P a x

omit [Fintype A] in
/-- The designated outcome projection is orthogonal (eq:jointM). -/
lemma right_orth (x : A) : Orth (right P a x) := HS.orth _ _
omit [Fintype A] in
/-- The complementary wrong-answer projection is orthogonal (eq:jointM). -/
lemma wrong_orth (x : A) : Orth (wrong P a x) := orth_complement (right_orth P a x)

omit [Fintype A] in
/-- The wrong component is the residual after removing the designated answer (eq:jointM). -/
lemma residual (x : A) : wrong P a x *ᵥ u = u-right P a x *ᵥ u := by
  rw [wrong,sub_mulVec,one_mulVec]

omit [Fintype A] in
/-- Expand wrong-after-correct energy retaining the negative cross term (eq:jointM). -/
lemma wrong_pair (x y : A) :
    N₂ (wrong P a y *ᵥ right P a x *ᵥ u) ≤ N₂ (wrong P a y *ᵥ u) + N₂ (wrong P a x *ᵥ u)
      - 2*ip (wrong P a x *ᵥ u) (wrong P a y *ᵥ u) := by
  have e : right P a x *ᵥ u = u - wrong P a x *ᵥ u := by rw [residual,sub_sub_cancel]
  rw [e,mulVec_sub,sq_sub,ip_sym,(wrong_orth P a y).inner]
  exact sub_le_sub (add_le_add le_rfl ((wrong_orth P a y).contract _)) le_rfl

/-- Averaging the cross term yields a deduction for the squared mean wrong component (eq:jointM). -/
theorem correct_cost :
    p.E (fun x => p.E fun y => 2*N₂ (wrong P a y *ᵥ right P a x *ᵥ u)) ≤
    4*p.E (fun x => N₂ (wrong P a x *ᵥ u)) -
    4*N₂ (p.mean (fun x => wrong P a x *ᵥ u)) := by
  refine le_trans (p.mono fun x => p.mono fun y =>
    mul_le_mul_of_nonneg_left (wrong_pair P a u x y) (by norm_num : (0:ℝ) ≤ 2)) ?_
  simp only [p.scale,p.sub,p.add,p.const,← Draw.mean_ip,← Draw.ip_mean,ip_self]
  exact le_of_eq (by ring)

#print axioms correct_cost
end Leakage
end MIPStar.GapFormal.ScalePrice
