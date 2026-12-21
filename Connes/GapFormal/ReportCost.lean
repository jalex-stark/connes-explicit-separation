import Connes.GapFormal.LeakCharge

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

section
variable [DecidableEq ι] (p : Draw A)

section
variable (P : A → Projectors F ι) (a : A → F) (u : ι → ℂ)

/-- Projection reporting the designated value at an index. -/
def right (x : A) := (P x).E (a x)
/-- Projection onto any other value. -/
def wrong (x : A) := 1 - right P a x

omit [Fintype A] in
/-- The designated outcome projection is orthogonal. -/
lemma right_orth (x : A) : Orth (right P a x) := HS.orth _ _
omit [Fintype A] in
/-- The complementary wrong-answer projection is orthogonal. -/
lemma wrong_orth (x : A) : Orth (wrong P a x) := orth_complement (right_orth P a x)

omit [Fintype A] in
/-- The wrong component is the residual after removing the designated answer. -/
lemma residual (x : A) : wrong P a x *ᵥ u = u-right P a x *ᵥ u := by
  rw [wrong,sub_mulVec,one_mulVec]

omit [Fintype A] in
/-- Expand wrong-after-correct energy retaining the negative cross term. -/
lemma wrong_pair (x y : A) :
    N₂ (wrong P a y *ᵥ right P a x *ᵥ u) ≤ N₂ (wrong P a y *ᵥ u) + N₂ (wrong P a x *ᵥ u)
      - 2*ip (wrong P a x *ᵥ u) (wrong P a y *ᵥ u) := by
  have e : right P a x *ᵥ u = u - wrong P a x *ᵥ u := by rw [residual,sub_sub_cancel]
  rw [e,mulVec_sub,sq_sub,ip_sym,(wrong_orth P a y).inner]
  exact sub_le_sub (add_le_add le_rfl ((wrong_orth P a y).contract _)) le_rfl

/-- Averaging the cross term yields a deduction for the squared mean wrong component. -/
theorem correct_cost :
    p.E (fun x => p.E fun y => 2*N₂ (wrong P a y *ᵥ right P a x *ᵥ u)) ≤
    4*p.E (fun x => N₂ (wrong P a x *ᵥ u)) -
    4*N₂ (p.mean (fun x => wrong P a x *ᵥ u)) := by
  refine le_trans (p.mono fun x => p.mono fun y =>
    mul_le_mul_of_nonneg_left (wrong_pair P a u x y) (by norm_num : (0:ℝ) ≤ 2)) ?_
  simp only [p.scale,p.sub,p.add,p.const,← Draw.mean_ip,← Draw.ip_mean,ip_self]
  exact le_of_eq (by ring)

end

/-! Dinur/paper/costreuse.tex, improved numerator in costweighted.tex, eq:jointM. At a fixed
report discard equal slots before charging wrong outcomes. -/
local notation "U₁₂" => (Draw.uniform (Fin 12))

variable (P : A → Projectors Seven ι) (a : A → Seven) (u : ι → ℂ)
  (M : Fin 12 → POVM Seven ι) (b : Digest) (r : A → Fin 12)

/-- Excluding one specified slot retains eleven twelfths of a constant. -/
lemma except_slot (i : Fin 12) (x : ℝ) :
    (U₁₂).E (fun j => if i = j then 0 else x) = (11/12)*x := by
  have e (j) : (if i = j then (0:ℝ) else x) = x - if i = j then x else 0 := by
    split <;> simp
  simp only [e,Draw.sub,Draw.const]
  simp only [Draw.uniform,Draw.E,Fintype.card_fin,Nat.cast_ofNat,
    ← Finset.mul_sum,sum_ite_eq,mem_univ,if_true]
  ring

/-- Batch charge coefficient after removing coincident slots. -/
def numerator := 4+(11/12)*(1-chi)

/-- Mean leakage charge with coincident slots excluded. -/
def bill :=
  p.E fun x => (U₁₂).E fun j => if r x = j then 0 else leak (P x) (M j) u

/-- Average energy of the wrong-answer projections. -/
def paid := p.E (fun x => N₂ (wrong P a x *ᵥ u))
/-- Mean of the wrong-answer vectors. -/
def debit := p.mean (fun x => wrong P a x *ᵥ u)

/-- Bound the leakage charge while retaining four times the energy of the mean as a deduction. -/
theorem claim
    (h : ∀ v, (U₁₂).E (fun j => ip v (v-(M j).E (b j) *ᵥ v)) = paid p P a v) :
    bill p P u M r ≤ numerator*paid p P a u - 4*N₂ (debit p P a u) := by
  refine le_trans (p.mono fun x => Draw.mono _ fun j =>
    charge (P x) u (M j) (a x) (b j) (r x = j)) ?_
  have e (x) : u - (P x).E (a x) *ᵥ u = wrong P a x *ᵥ u := (residual P a u x).symm
  simp only [Draw.add,except_slot,Draw.scale,h,e,paid,debit]
  have hc := correct_cost p P a u
  simp only [right,p.scale] at hc
  unfold numerator
  linarith only [hc]

end

/-! Dinur/paper/costreuse.tex and costshort.tex, eq:merged. The batch report disappears from the
leakage when its orthogonal blocks are summed. -/
section
variable [DecidableEq ι] (P : Projectors A ι) (M : POVM B ι) (u : ι → ℂ)
variable (Q : Projectors F ι)

/-- A commuting remote operator also commutes with the pinched effect. -/
lemma pinch_commutes {D : Op ι} (R : Op ι) (h : ∀ a, Commute D (P.E a))
    (g : Commute D R) : Commute D (HS.pinch P R) := by
  unfold Commute SemiconjBy HS.pinch
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun a _ => (((h a).mul_right g).mul_right (h a)).eq

omit [DecidableEq ι] in
/-- Commuting operators can be exchanged on a vector. -/
lemma commute_apply {D E : Op ι} (h : Commute D E) :
    D *ᵥ E *ᵥ u = E *ᵥ D *ᵥ u := by rw [mulVec_mulVec,mulVec_mulVec,h.eq]

/-- Summing remote report blocks restores the original leakage. -/
theorem erase (h : ∀ b a, Commute (Q.E b) (P.E a)) (g : ∀ b c, Commute (Q.E b) (M.E c)) :
    ∑ b, leak P M (Q.E b *ᵥ u) = leak P M u := by
  have e (b : F) (c : B) := commute_apply u
    (pinch_commutes P (M.E c) (h b) (g b c)).symm
  simp only [leak,e,sum_sub_distrib,resolve]
  rw [sum_comm]
  simp only [resolve]

/-- Orthogonal report vectors have additive squared energy. -/
lemma direct (v : F → ι → ℂ) (h : ∀ d, Q.E d *ᵥ v d = v d) :
    ∑ d, N₂ (v d) = N₂ (∑ d, v d) := by
  have e (d) : Q.E d *ᵥ ∑ b, v b = v d := by
    rw [mulVec_sum,sum_eq_single d]
    · exact h d
    · intro b _ hb
      calc
        _ = Q.E d *ᵥ Q.E b *ᵥ v b := congrArg (Q.E d *ᵥ ·) (h b).symm
        _ = _ := by rw [mulVec_mulVec,BridgePath.proj_orthogonal Q d b (Ne.symm hb),zero_mulVec]
    · simp
  exact (sum_congr rfl fun d _ => congrArg BridgeJoin.sq (e d).symm).trans (resolve Q _)

end

/-! The operator I−B_h at a
fixed batch question, averaged over the slot and the private line draw. -/
variable [DecidableEq ι] (p : Draw A) (P : A → Projectors Seven ι)
  (u : ι → ℂ)
local notation "U₁₂" => (Draw.uniform (Fin 12))

variable (P : A → Projectors Seven ι) (a : A → Seven) (u : ι → ℂ)
  (M : Fin 12 → POVM Seven ι) (r : A → Fin 12)
variable (Q : Projectors Digest ι)

/-- The batch measurement commutes with each local test outcome. -/
def Apart := ∀ b x c, Commute (Q.E b) ((P x).E c)

/-- Joint projection onto a fixed digest and an inconsistent local readout. -/
def err (b : Digest) (x : A) := wrong P (b ∘ r) x * Q.E b
/-- Total failure operator averaged over the local test given the digest. -/
def penalty := ∑ b, mix p.w (err P r Q b)

omit [Fintype A] in
/-- Each inconsistent readout with a fixed digest is an orthogonal event. -/
lemma err_orth (h : Apart P Q) (b : Digest) (x : A) : Orth (err P r Q b x) := by
  exact (wrong_orth P (b ∘ r) x).joint (HS.orth Q b)
    ((Commute.one_right _).sub_right (h b x (b (r x)))).symm.eq

/-- Summed failure mass gives the quadratic form of the penalty. -/
lemma paid_sum (h : Apart P Q) :
    ∑ b, paid p P (b ∘ r) (Q.E b *ᵥ u) = ip u (penalty p P r Q *ᵥ u) := by
  have e (b : Digest) (x : A) : N₂ (wrong P (b ∘ r) x *ᵥ Q.E b *ᵥ u) =
      ip u (err P r Q b x *ᵥ u) := by
    rw [mulVec_mulVec]; exact (err_orth P r Q h b x).energy u
  simp only [paid,Draw.E,e,penalty,mix,sum_mulVec,ip_sum_r,smul_mulVec,ip_smul_r]

/-- The mean wrong vector stays in the selected digest block. -/
lemma debit_block (h : Apart P Q) (b : Digest) :
    Q.E b *ᵥ debit p P (b ∘ r) (Q.E b *ᵥ u) = debit p P (b ∘ r) (Q.E b *ᵥ u) := by
  have e (x : A) := commute_apply (Q.E b *ᵥ u) (D:=Q.E b) (E:=wrong P (b ∘ r) x)
    ((Commute.one_right _).sub_right (h b x (b (r x))))
  simp only [debit,Draw.mean,mulVec_sum,Matrix.mulVec_smul,e,(HS.orth Q b).applied]

/-- Orthogonal digest blocks give the squared norm of the full penalty action. -/
lemma debit_sum (h : Apart P Q) :
    ∑ b, N₂ (debit p P (b ∘ r) (Q.E b *ᵥ u)) = N₂ (penalty p P r Q *ᵥ u) := by
  rw [direct Q _ (debit_block p P u r Q h)]
  simp only [debit,Draw.mean,penalty,mix,sum_mulVec,smul_mulVec,mulVec_mulVec,err]

end Leakage
end MIPStar.GapFormal.ScalePrice
