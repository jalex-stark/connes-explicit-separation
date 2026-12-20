import Connes.GapFormal.QuadLetters

/-! costpower.tex, eq:quadratic. Matrix-valued conditional projections. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {O I X ι : Type} [Fintype O] [Fintype I] [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype ι] [DecidableEq ι] {p : Draw I} {z : O → I → X}
local notation "UX" => Draw.uniform X

namespace Letters
variable (h : Letters p z) (S : I → Op ι)


/-- Project onto the functions of the letter at a (eq:quadratic). -/
def seen (a : O) (x : X) := mix (h.given a x).w S

/-- Sum of the projections (eq:quadratic). -/
def total (i : I) := ∑ a, h.seen S a (z a i)

/-- Sum of their second moments (eq:quadratic). -/
def bill := ∑ a, mix (UX).w fun x => h.seen S a x * h.seen S a x

omit [Fintype ι] [DecidableEq ι] [Fintype O] in
/-- Averaging a conditional projection recovers the original mean (eq:quadratic). -/
lemma seen_mean (a : O) : mix (UX).w (h.seen S a) = mix p.w S :=
  h.cond a (fun _ => S)

omit [DecidableEq ι] in
/-- Compute the cross moment with the projection sum on the left (eq:quadratic). -/
lemma left : mix p.w (fun i => h.total S i*S i) = h.bill S := by
  simp only [total,Finset.sum_mul,m_sum,bill]
  refine sum_congr rfl fun a _ => ?_
  rw [← h.cond a (fun x i => h.seen S a x*S i)]
  simp only [m_left,seen]

omit [DecidableEq ι] in
/-- Compute the cross moment with the projection sum on the right (eq:quadratic). -/
lemma right : mix p.w (fun i => S i*h.total S i) = h.bill S := by
  simp only [total,Finset.mul_sum,m_sum,bill]
  refine sum_congr rfl fun a _ => ?_
  rw [← h.cond a (fun x i => S i*h.seen S a x)]
  simp only [m_right,seen]

omit [DecidableEq ι] in
/-- Orthogonality gives the second moment of the centered projection sum (eq:quadratic). -/
theorem diag (e : mix p.w S = 0) :
    mix p.w (fun i => h.total S i*h.total S i) = h.bill S := by
  simp only [total,Finset.sum_mul,Finset.mul_sum,m_sum,bill]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a]
  · exact h.letter a (fun x => h.seen S a x * h.seen S a x)
  · intro b _ ne
    rw [h.pairMix ne (h.seen S b) (h.seen S a),h.seen_mean,e,Matrix.zero_mul]
  · simp

#print axioms left
#print axioms right
#print axioms diag
end Letters
end MIPStar.GapFormal.Power
