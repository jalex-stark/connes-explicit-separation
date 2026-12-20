import Connes.GapFormal.RawAverage

/-! costweighted.tex eq:jointM. Full scalar alphabet with all slots, including the diagonal. -/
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

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


namespace Fault
variable (p : Draw A) (P : A → Projectors F ι) (a : A → F) (u : ι → ℂ)

/-- Outcome projector selected by a fixed raw report (eq:jointM). -/
def right (x : A) := (P x).E (a x)
/-- Projector onto the remaining outcomes (eq:jointM). -/
def wrong (x : A) := 1 - right P a x

omit [Fintype A] in
/-- The matching effect is an orthogonal projector (eq:jointM). -/
lemma right_orth (x : A) : Orth (right P a x) := HS.orth _ _
omit [Fintype A] in
/-- The mismatching effect is an orthogonal projector (eq:jointM). -/
lemma wrong_orth (x : A) : Orth (wrong P a x) := orth_complement (right_orth P a x)

omit [Fintype A] in
/-- Applying mismatch subtracts the matching component (eq:jointM). -/
lemma residual (x : A) : wrong P a x *ᵥ u = u-right P a x *ᵥ u := by
  rw [wrong,sub_mulVec,one_mulVec]

omit [Fintype A] in
/-- Expand the mismatch after a matching projection (eq:jointM). -/
lemma wrong_pair (x y : A) :
    N₂ (wrong P a y *ᵥ right P a x *ᵥ u) ≤ N₂ (wrong P a y *ᵥ u) + N₂ (wrong P a x *ᵥ u)
      - 2*ip (wrong P a x *ᵥ u) (wrong P a y *ᵥ u) := by
  have e : right P a x *ᵥ u = u - wrong P a x *ᵥ u := by rw [residual,sub_sub_cancel]
  rw [e,mulVec_sub,sq_sub,ip_sym,(wrong_orth P a y).inner]
  exact sub_le_sub (add_le_add le_rfl ((wrong_orth P a y).contract _)) le_rfl

/-- Average the two-position cost keeping the square of the mean failure (eq:jointM). -/
theorem correct_cost :
    p.E (fun x => p.E fun y => 2*N₂ (wrong P a y *ᵥ right P a x *ᵥ u)) ≤
    4*p.E (fun x => N₂ (wrong P a x *ᵥ u)) -
    4*N₂ (p.mean (fun x => wrong P a x *ᵥ u)) := by
  refine le_trans (p.mono fun x => p.mono fun y =>
    mul_le_mul_of_nonneg_left (wrong_pair P a u x y) (by norm_num : (0:ℝ) ≤ 2)) ?_
  simp only [p.scale,p.sub,p.add,p.const,← Draw.mean_ip,← Draw.ip_mean,ip_self]
  exact le_of_eq (by ring)

#print axioms correct_cost

/-- Mean squared mismatch of the fixed report (eq:jointM). -/
def paid := p.E (fun x => N₂ (wrong P a x *ᵥ u))
/-- Mean mismatched component for the fixed report (eq:jointM). -/
def debit := p.mean (fun x => wrong P a x *ᵥ u)

omit [Fintype A] in
/-- Bound leakage using the wrong effects at the two positions (eq:jointM). -/
lemma charge (N : POVM F ι) (x : A) (c : F) :
    Leakage.leak (P x) N u ≤ N₂ (wrong P a x *ᵥ u) +
    2*ip (right P a x *ᵥ u) (right P a x *ᵥ u - N.E c *ᵥ right P a x *ᵥ u) := by
  rw [residual,Leakage.split _ _ _ (a x),add_comm]
  refine add_le_add ?_ (Leakage.correct _ _ _ _ _)
  exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonnegative _)

variable {T : Type} [Fintype T] [Nonempty T] (M : T → POVM F ι) (b : T → F)
local notation "Par" => (Draw.uniform T)
/-- Mean leakage including coincident positions (eq:jointM). -/
def cost := p.E fun x => (Par).E fun j => Leakage.leak (P x) (M j) u

/-- Upper bound the full raw leakage by five times the cost minus the square correction
(eq:jointM). -/
theorem claim
    (h : ∀ v, (Par).E (fun j => ip v (v-(M j).E (b j) *ᵥ v)) = paid p P a v) :
    cost p P u M ≤ 5*paid p P a u - 4*N₂ (debit p P a u) := by
  refine le_trans (p.mono fun x => Draw.mono _ fun j => charge P a u (M j) x (b j)) ?_
  simp only [Draw.add,Draw.const,Draw.scale,h,paid,debit]
  have hc := correct_cost p P a u
  simp only [p.scale] at hc
  linarith only [hc]

#print axioms claim
end Fault
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
