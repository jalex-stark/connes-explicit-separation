import Connes.GapFormal.RawRemote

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

section
variable (p : Draw A) (P : A → Projectors F ι) (a : A → F) (u : ι → ℂ)

/-- Outcome projector selected by a fixed raw report. -/
def right (x : A) := (P x).E (a x)
/-- Projector onto the remaining outcomes. -/
def wrong (x : A) := 1 - right P a x

omit [Fintype A] in
/-- The matching effect is an orthogonal projector. -/
lemma right_orth (x : A) : Orth (right P a x) := HS.orth _ _
omit [Fintype A] in
/-- The mismatching effect is an orthogonal projector. -/
lemma wrong_orth (x : A) : Orth (wrong P a x) := orth_complement (right_orth P a x)

omit [Fintype A] in
/-- Applying mismatch subtracts the matching component. -/
lemma residual (x : A) : wrong P a x *ᵥ u = u-right P a x *ᵥ u := by
  rw [wrong,sub_mulVec,one_mulVec]

omit [Fintype A] in
/-- Expand the mismatch after a matching projection. -/
lemma wrong_pair (x y : A) :
    N₂ (wrong P a y *ᵥ right P a x *ᵥ u) ≤ N₂ (wrong P a y *ᵥ u) + N₂ (wrong P a x *ᵥ u)
      - 2*ip (wrong P a x *ᵥ u) (wrong P a y *ᵥ u) := by
  have e : right P a x *ᵥ u = u - wrong P a x *ᵥ u := by rw [residual,sub_sub_cancel]
  rw [e,mulVec_sub,sq_sub,ip_sym,(wrong_orth P a y).inner]
  exact sub_le_sub (add_le_add le_rfl ((wrong_orth P a y).contract _)) le_rfl

/-- Average the two-position cost keeping the square of the mean failure. -/
theorem correct_cost :
    p.E (fun x => p.E fun y => 2*N₂ (wrong P a y *ᵥ right P a x *ᵥ u)) ≤
    4*p.E (fun x => N₂ (wrong P a x *ᵥ u)) -
    4*N₂ (p.mean (fun x => wrong P a x *ᵥ u)) := by
  refine le_trans (p.mono fun x => p.mono fun y =>
    mul_le_mul_of_nonneg_left (wrong_pair P a u x y) (by norm_num : (0:ℝ) ≤ 2)) ?_
  simp only [p.scale,p.sub,p.add,p.const,← Draw.mean_ip,← Draw.ip_mean,ip_self]
  exact le_of_eq (by ring)

/-- Mean squared mismatch of the fixed report. -/
def paid := p.E (fun x => N₂ (wrong P a x *ᵥ u))
/-- Mean mismatched component for the fixed report. -/
def debit := p.mean (fun x => wrong P a x *ᵥ u)

omit [Fintype A] in
/-- Bound leakage using the wrong effects at the two positions. -/
lemma charge (N : POVM F ι) (x : A) (c : F) :
    Leakage.leak (P x) N u ≤ N₂ (wrong P a x *ᵥ u) +
    2*ip (right P a x *ᵥ u) (right P a x *ᵥ u - N.E c *ᵥ right P a x *ᵥ u) := by
  rw [residual,Leakage.split _ _ _ (a x),add_comm]
  refine add_le_add ?_ (Leakage.correct _ _ _ _ _)
  exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonnegative _)

variable {T : Type} [Fintype T] [Nonempty T] (M : T → POVM F ι) (b : T → F)
local notation "Par" => (Draw.uniform T)
/-- Mean leakage including coincident positions. -/
def cost := p.E fun x => (Par).E fun j => Leakage.leak (P x) (M j) u

/-- Upper bound the full raw leakage by five times the cost minus the square correction. -/
theorem claim
    (h : ∀ v, (Par).E (fun j => ip v (v-(M j).E (b j) *ᵥ v)) = paid p P a v) :
    cost p P u M ≤ 5*paid p P a u - 4*N₂ (debit p P a u) := by
  refine le_trans (p.mono fun x => Draw.mono _ fun j => charge P a u (M j) x (b j)) ?_
  simp only [Draw.add,Draw.const,Draw.scale,h,paid,debit]
  have hc := correct_cost p P a u
  simp only [p.scale] at hc
  linarith only [hc]

end

/-! costfirst.tex and costweighted.tex eq:jointM. Average over arbitrary full reports. -/
section
variable (p : Draw A) (P : A → Projectors F ι) (u : ι → ℂ)
variable {T : Type} [Fintype T] [Nonempty T] (M : T → POVM F ι)
  (r : A → T) (Q : Projectors B ι) (f : T → B → F)
local notation "Par" => (Draw.uniform T)

/-- Require the full report to commute with every readout. -/
def Apart := ∀ b x c, Commute (Q.E b) ((P x).E c)

/-- Joint projector for a fixed report and scalar error. -/
def term (b : B) (x : A) := wrong P (fun x => f (r x) b) x * Q.E b
/-- Sum the mean error terms over the reported answers. -/
def penalty := ∑ b, mix p.w (term P r Q f b)

omit [Fintype A] in
omit [Fintype T] [Nonempty T] in
/-- Each joint error term is an orthogonal projection. -/
lemma err_orth (h : Apart P Q) (b : B) (x : A) : Orth (term P r Q f b x) := by
  exact (wrong_orth P (fun x => f (r x) b) x).joint (HS.orth Q b)
    ((Commute.one_right _).sub_right (h b x (f (r x) b))).symm.eq

omit [Fintype T] [Nonempty T] in
/-- Sum the fixed-report costs to obtain the failure form. -/
lemma paid_sum (h : Apart P Q) :
    ∑ b, paid p P (fun x => f (r x) b) (Q.E b *ᵥ u) = ip u (penalty p P r Q f *ᵥ u) := by
  have e (b : B) (x : A) : N₂ (wrong P (fun x => f (r x) b) x *ᵥ Q.E b *ᵥ u) =
      ip u (term P r Q f b x *ᵥ u) := by
    rw [mulVec_mulVec]; exact (err_orth P r Q f h b x).energy u
  simp only [paid,Draw.E,e,penalty,mix,sum_mulVec,ip_sum_r,smul_mulVec,ip_smul_r]

omit [Fintype T] [Nonempty T] in
/-- Each mean error vector stays in its report block. -/
lemma debit_block (h : Apart P Q) (b : B) :
    Q.E b *ᵥ debit p P (fun x => f (r x) b) (Q.E b *ᵥ u) =
      debit p P (fun x => f (r x) b) (Q.E b *ᵥ u) := by
  have e (x : A) := commute_apply (Q.E b *ᵥ u) (D:=Q.E b) (E:=wrong P (fun x => f (r x) b) x)
    ((Commute.one_right _).sub_right (h b x (f (r x) b)))
  simp only [debit,Draw.mean,mulVec_sum,Matrix.mulVec_smul,e,(HS.orth Q b).applied]

omit [Fintype T] [Nonempty T] in
/-- Orthogonality combines the mean error squares into one square. -/
lemma debit_sum (h : Apart P Q) :
    ∑ b, N₂ (debit p P (fun x => f (r x) b) (Q.E b *ᵥ u)) = N₂ (penalty p P r Q f *ᵥ u) := by
  rw [Leakage.direct Q _ (debit_block p P u r Q f h)]
  simp only [debit,Draw.mean,penalty,mix,sum_mulVec,smul_mulVec,mulVec_mulVec,term]

/-- Sum out the commuting report to restore the original leakage. -/
lemma erase_cost (h : Apart P Q) (g : ∀ b j c, Commute (Q.E b) ((M j).E c)) :
    ∑ b, cost p P (Q.E b *ᵥ u) M = cost p P u M := by
  simp only [cost,← Draw.sum]
  exact p.cong fun x => Draw.cong _ fun j => Leakage.erase _ _ _ Q
    (fun b => h b x) (fun b => g b j)

/-- Control raw leakage by the failure effect and its square. -/
theorem upper (h : Apart P Q)
    (g : ∀ b j c, Commute (Q.E b) ((M j).E c))
    (hm : ∀ (b : B) v,
      (Par).E (fun j => ip v (v-(M j).E (f j b) *ᵥ v)) =
        paid p P (fun x => f (r x) b) v) :
    cost p P u M ≤ 5*ip u (penalty p P r Q f *ᵥ u) -
    4*N₂ (penalty p P r Q f *ᵥ u) := by
  rw [← erase_cost p P u M Q h g]
  refine (sum_le_sum fun b _ => claim p P (fun x => f (r x) b) (Q.E b *ᵥ u)
    M (fun i => f i b) (hm b)).trans_eq ?_
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,paid_sum p P u r Q f h,
    debit_sum p P u r Q f h]

end

/-! The private comparison can use any line through each slot. -/
variable {T : Type} [Fintype T] [Nonempty T] (S : Scan F ι) (u : ι → ℂ)
  (x : T → Point F) (Q : Projectors B ι) (f : T → B → F)
local notation "Par" => (Draw.uniform T)

/-- Select a raw slot followed by a private line through the resulting point. -/
def hidden := (Par).bind fun i => (S.lines (x i)).map (i,·)
/-- Read a scalar on the selected private line. -/
def firstP (z : T × Line F) := S.P (x z.1) z.2
/-- Compare that scalar with a full report evaluated at the selected slot. -/
def loss := penalty (hidden S x) (firstP S x) Prod.fst Q f
/-- Require the full report to commute with the primary measurements. -/
def free := ∀ b z w c, Commute (Q.E b) ((S.P z w).E c)

/-- Compute the average failure against a point measurement. -/
lemma mean_wrong (z : Point F) (c : F) :
    ip u (u-(S.M z).E c *ᵥ u) =
    (S.lines z).E fun w => N₂ ((1-(S.P z w).E c) *ᵥ u) := by
  simp only [Scan.M,Leakage.avg,mix,sum_mulVec,smul_mulVec,ip_sub_r,ip_sum_r,ip_smul_r,
    sub_mulVec,one_mulVec,ip_self,(HS.orth _ _).complement,(HS.orth _ _).energy,Draw.sub,
    Draw.const]
  rfl

omit [Fintype B] in
/-- Averaging slot failures recovers the private comparison cost. -/
lemma equal_wrong (b : B) (v : ι → ℂ) :
    (Par).E (fun j => ip v (v-(S.M (x j)).E (f j b) *ᵥ v)) =
    paid (hidden S x) (firstP S x) (fun z => f z.1 b) v := by
  simp only [mean_wrong,paid,hidden,Draw.bind_E,Draw.map_E]
  rfl

/-- Mean leakage with the second point measurement averaged over lines. -/
def debt := cost (hidden S x) (firstP S x) u (fun i => S.M (x i))

/-- Charge private leakage to the raw report loss and its square. -/
theorem debt_bound (h : free S Q) :
    debt S u x ≤ 5*ip u (loss S x Q f *ᵥ u) - 4*N₂ (loss S x Q f *ᵥ u) :=
  upper (hidden S x) (firstP S x) u (fun i => S.M (x i)) _ Q f
    (fun b z c => h b (x z.1) z.2 c)
    (fun b j c => mix_comm (S.lines (x j)) _ fun w => h b (x j) w c)
    (equal_wrong S x f)

/-- Expand the private leakage over two independent raw slots. -/
lemma expand :
    debt S u x = (Par).E fun i => (Par).E fun j => S.original u (x i) (x j) := by
  simp only [debt,cost,hidden,Draw.bind_E,Draw.map_E]
  exact (Par).cong fun i => Draw.flip _ _ _

end Fault

/-! costfirst.tex. The full report batch is the opposite player's ordinary measurement (sec:intermediate). -/
open Real Decoder

variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Fault

variable [DecidableEq F] (S H : Scan F ι) (s : Slots e L T)
  (Q : L → Projectors B ι) (f : L → T → B → F)

section

omit [Field F] in
/-- Sum report agreement over scalar readouts of the report. -/
lemma agree (P : Projectors F ι) (R : Projectors B ι) (y : B → F) :
    ∑ b, P.E (y b)*R.E b = ∑ a, P.E a * (HS.coarse R y).E a := by
  simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_ite,Matrix.mul_zero,sum_ite_eq,mem_univ,if_true]

/-- Compute slot failure using the readout of the full report. -/
lemma slot (w : L) (i : T) (l : Line F) :
    ∑ b, term (firstP S (s.atPt w)) Prod.fst (Q w) (f w) b (i,l) =
    1 - ∑ a, (S.P (s.atPt w i) l).E a * (HS.coarse (Q w) (f w i)).E a := by
  simp only [term,wrong,Fault.right,firstP,Matrix.sub_mul,Matrix.one_mul,sum_sub_distrib,
    (Q w).sum]
  rw [agree]

/-- Agreement operator between the point mean and a slot measurement. -/
def slotScore (x : Point F) (P : Projectors F ι) := ∑ a, (S.M x).E a * P.E a

/-- Write loss on a raw line as one minus average slot agreement. -/
lemma loss_score (w : L) :
    loss S (s.atPt w) (Q w) (f w) =
      1 - mix (Par).w (fun i => slotScore S (s.atPt w i) (HS.coarse (Q w) (f w i))) := by
  rw [loss,penalty,mix_sum,hidden,m_bind]
  simp only [m_map,slot,m_sub,m_const]
  simp only [slotScore,Scan.M,Leakage.avg,m_sum,m_right]

/-- Mean full report failure equals ordinary point failure. -/
theorem ordinary_eq (g : H.lines = e.lines)
    (k : ∀ w i, H.P (s.atPt w i) (s.prompt w i) = HS.coarse (Q w) (f w i)) :
    mix (Lns).w (fun w => loss S (s.atPt w) (Q w) (f w)) = ordinary S H := by
  simp only [loss_score,m_sub,m_const,← k]
  rw [Review.across s (G:=fun x l => slotScore S x (H.P x l))]
  simp only [slotScore,m_sum,m_left,ordinary,valueOp,primary,Scan.M,Leakage.avg,g]

end

/-! All q parameters, counting only the distinct pairs for the lower bound. -/
variable (u : ι → ℂ)

omit [DecidableEq F] in
/-- Retain only distinct slot pairs to lower bound the mean line leakage (sec:intermediate). -/
lemma floor :
    (1-1/262144)*S.amount u ≤ (Lns).E (fun w => debt S u (s.atPt w)) := by
  simp only [expand]
  rw [Draw.flip]
  refine le_trans (le_of_eq (Draw.const (Par) _).symm) ((Par).mono fun i => ?_)
  rw [Draw.flip]
  have g : (Par).E (fun j => S.amount u -
      if i = j then S.amount u else 0) = (1-1/262144)*S.amount u := by
    rw [Draw.sub,Draw.const,s.diagonal]
    ring
  rw [← g]
  apply (Par).mono
  intro j
  by_cases a : i = j
  · rw [if_pos a,sub_self]
    exact (Lns).nn fun _ => Draw.nn _ fun _ => leak_nn _ _ _
  rw [if_neg a,sub_zero,s.pair i j a (S.original u)]
  exact le_rfl

/-- Control discounted leakage by ordinary loss and its negative square (sec:intermediate). -/
theorem ceiling (g : H.lines = e.lines)
    (k : ∀ w i, H.P (s.atPt w i) (s.prompt w i) = HS.coarse (Q w) (f w i))
    (h : ∀ w, free S (Q w)) :
    (1-1/262144)*S.amount u ≤
    5*ip u (ordinary S H *ᵥ u) - 4*N₂ (ordinary S H *ᵥ u) := by
  have c := (Lns).mono fun w => debt_bound S u (s.atPt w) (Q w) (f w) (h w)
  rw [Draw.sub,Draw.scale,Draw.scale] at c
  refine (floor S s u).trans (c.trans ?_)
  rw [← ordinary_eq S H s Q f g k,apply_mix,Draw.mean_ip]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ((Lns).jensen _) (by norm_num))

end Fault

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
