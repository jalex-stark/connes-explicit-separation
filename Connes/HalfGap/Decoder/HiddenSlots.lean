import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Dinur/paper/costreuse.tex. At a fixed point the slot index has
uniform law. At two fixed points only terms with distinct slots
are retained in the lower bound on the merged leakage. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Hash
open Signal Wire Finset Curve
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F]
local notation "U" => (Draw.uniform (Fin 12))
local notation "Pts" => (Draw.uniform (Point F))
local notation "Axes" => (Draw.uniform (Coord F))
variable (s : Fin 12 ↪ F)

/-- Conditional on one slot point the position index remains uniform (sec:reuse). -/
lemma hidden (f : Fin 12 → Point F → ℝ) :
    (Axes).E (fun z => (U).E (fun i => f i (slot s z i))) =
    (Pts).E (fun x => (U).E (fun i => f i x)) := by
  rw [Draw.flip,(Pts).flip]
  exact Draw.cong _ fun i => Curve.one s i (f i)

/-- Remove coincident slot indices when using the two-point uniform law (sec:reuse). -/
lemma distinct (f : Fin 12 → Fin 12 → Coord F → ℝ) :
    (Axes).E (fun z => (U).E (fun i => (U).E (fun j =>
      if i = j then 0 else f i j (slot s z i,slot s z j)))) =
    (Axes).E (fun z => (U).E (fun i => (U).E (fun j => if i = j then 0 else f i j z))) := by
  rw [(Axes).flip,(Axes).flip (f:=fun z i => (U).E (fun j => if i = j then 0 else f i j z))]
  refine Draw.cong _ fun i => ?_
  rw [(Axes).flip,(Axes).flip (f:=fun z j => if i = j then 0 else f i j z)]
  refine Draw.cong _ fun j => ?_
  by_cases h : i = j
  · simp only [if_pos h]
  simp only [if_neg h]
  exact Curve.two s h (f i j)
variable (b : Codes.Bundle F) (m : Masks F) (h : m.Fits b)
include h

/-- The hidden point and the single slot readout have the required joint law (sec:reuse). -/
theorem marginal (f : Point F → FunctionSet F → ℝ) :
    (bunch F b.law).E (fun u => (U).E fun i => f (member b.slots u i) (b.hash u.2.2 i)) =
    (Pts).E (fun x => m.random.E (f x)) := by
  rw [bunch_E,Draw.flip]
  refine Eq.trans (Draw.cong _ fun k =>
    hidden b.slots (fun i z => f z (b.hash k i))) ?_
  rw [Draw.flip]
  exact Draw.cong _ fun x => h.single (f x)

/-- Distinct batch slots dominate the comparison law at the stated pair factor (sec:reuse). -/
theorem pair_floor (f : Point F → Point F → FunctionSet F → FunctionSet F → ℝ)
    (hf : ∀ x y i j, 0 ≤ f x y i j) :
    (11/12)*Prism.factor*((Pts).E fun x => (Pts).E fun y => m.coupled.E
      fun z => f x y z.1 z.2) ≤
    (bunch F b.law).E (fun u => (U).E fun i => (U).E fun j =>
      if i = j then 0 else
        f (member b.slots u i) (member b.slots u j) (b.hash u.2.2 i) (b.hash u.2.2 j)) := by
  rw [bunch_E,(Axes).flip]
  refine le_trans ?_ (le_of_eq (Draw.cong b.law fun k => (distinct b.slots
    (fun i j z => f z.1 z.2 (b.hash k i) (b.hash k j))).symm))
  rw [b.law.flip,uniform_prod]
  simp only [slot_factor,Draw.scale,mul_assoc]
  simp only [← (Pts).scale]
  refine Draw.mono _ fun x => Draw.mono _ fun y => ?_
  exact mul_le_mul_of_nonneg_left (h.joint (f x y) (hf x y)) (by norm_num)

end MIPStar.GapFormal.Dim17.Hash
end

/-! Dinur/paper/costshort.tex eq:merged. Squared norms of sums
after coarsening a vector family to seven bits. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
variable (k : FunctionSet F) (v : F → ι → ℂ)
variable (m : Masks F)

/-- Compute the mean grouped energy at a fixed shared coefficient (eq:merged). -/
theorem second (a : Nine) :
    (m.atKey a).E (fun k => ∑ d, N₂ (gather k v d)) =
      (1-chi)*(∑ x, N₂ (v x))+chi*N₂ (∑ x, v x) := by
  have e (x y) : (m.atKey a).E (fun k => hit k x y) * ip (v x) (v y) =
      (if y = x then (1-chi)*N₂ (v x) else 0)+chi*ip (v x) (v y) := by
    by_cases h : y = x
    · subst y; simp only [hit,if_true,Draw.const,ip_self]; ring
    rw [m.fixed _ _ _ h,if_neg h,zero_add]
  simp only [compressed,Draw.sum,Draw.scale',e,sum_add_distrib,sum_ite_eq',mem_univ,if_true,
    sum_sq,Finset.mul_sum]

end Leakage
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costshort.tex eq:merged. Fix a fine block and
average the two collision indicators with its common value. Retain
the negative square of all other blocks until the final inequality. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
variable (m : Masks F) (v : F → ι → ℂ) (x : F)

/-- Average two collision indicators on the nonselected components (eq:merged). -/
lemma cross (y z : F) :
    m.random.E (fun k => hit k x y*hit k x z)*ip (v y) (v z) =
      (1-chi)^2*ip (main v x y) (main v x z) + chi*ip (v y) (v z) +
        chi*(1-chi)*(if z = y then N₂ (v y) else 0) -
        chi*(1-chi)*ip (other v x y) (other v x z) := by
  by_cases h : y = x
  · subst y
    by_cases e : z = x
    · subst z
      simp only [self,one_mul,Draw.const,main,other,if_true,ip]
      simp only [star_zero,zero_dotProduct,Complex.zero_re,BridgeJoin.sq]
      ring
    simp only [self,one_mul,m.mean e,main,other,if_true,if_neg e,iz,zi]
    ring
  by_cases e : z = x
  · subst z
    simp only [self,mul_one,m.mean h,main,other,if_true,if_neg h,if_neg (Ne.symm h),iz,zi]
    ring
  by_cases r : z = y
  · subst z
    simp only [square,m.mean h,main,other,if_neg h,if_true,zi]
    rw [ip_self (v y)]
    ring
  simp only [m.both h e r,main,other,if_neg h,if_neg e,if_neg r,zi]
  ring

/-- Exact second moment of a block singled out by its compressed label (eq:merged). -/
theorem first_exact :
    m.random.E (fun k => N₂ (block v x k)) =
    (1-chi)^2*N₂ (v x)+chi*N₂ (∑ y, v y) + chi*(1-chi)*(∑ y, N₂ (v y)) -
      chi*(1-chi)*N₂ (∑ y, other v x y) := by
  have h : ∑ y, main v x y = v x := by simp [main]
  have e (k : FunctionSet F) : N₂ (block v x k) =
      ∑ y, ∑ z, (hit k x y*hit k x z)*ip (v y) (v z) := by
    simp only [block,sum_sq,ip_smul_l,ip_smul_r,mul_assoc,mul_left_comm]
  simp only [e,Draw.sum,Draw.scale',cross,sum_sub_distrib,sum_add_distrib,
    ← Finset.mul_sum,← sum_sq,h,sum_ite_eq',mem_univ,if_true]

/-- Bound that moment using the individual energies and the total vector (eq:merged). -/
theorem first :
    m.random.E (fun k => N₂ (block v x k)) ≤
    (1-chi)^2*N₂ (v x)+chi*N₂ (∑ y, v y) + chi*(1-chi)*(∑ y, N₂ (v y)) := by
  rw [first_exact]
  exact sub_le_self _ (mul_nonneg (by norm_num [chi]) (sq_nonnegative _))

end Leakage
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costshort.tex eq:merged and costreuse.tex. At fixed norm
coefficient, averaging the second compression gives an exact factor. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] (P : Projectors A ι) (M : POVM B ι) (u : ι → ℂ)

/-- At a fixed shared key the second compression multiplies leakage by one minus the collision
rate (eq:merged). -/
theorem second_leak (m : Masks B) (a : Nine) :
    (m.atKey a).E (fun k => leak P (localPOVM M k) u) = (1-chi)*leak P M u := by
  simp only [leak,gather_pinched,Draw.sub,Draw.const,second,total]
  ring

end Leakage
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costshort.tex eq:merged for the shared-coefficient
law specified by Dinur/paper/costreuse.tex. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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

/-- The first coarsening retains at least the square of the noncollision fraction of the leakage
(eq:merged). -/
theorem first_leak (m : Masks A) :
    (1-chi)^2*leak P M u ≤ m.random.E (fun k => leak (HS.coarse P k) M u) := by
  have e (d : B) :
      m.random.E (fun k => N₂ (HS.pinch (HS.coarse P k) (M.E d) *ᵥ u)) ≤
      (1-chi)^2*N₂ (HS.pinch P (M.E d) *ᵥ u) + chi*N₂ (M.E d *ᵥ u) +
      chi*(1-chi)*(∑ x, ∑ y, N₂ (slice P M u d x y)) := by
    have h := sum_le_sum (s:=univ) fun x _ => first m (slice P M u d x) x
    simp only [at_merge,at_all,at_self,sum_add_distrib,← Finset.mul_sum,
      ← Draw.sum,resolve] at h
    exact h
  have h := sum_le_sum (s:=univ) fun d _ => e d
  simp only [sum_add_distrib,← Finset.mul_sum] at h
  have hp := mul_le_mul_of_nonneg_left (povm_cap M u) (show 0 ≤ chi by norm_num [chi])
  have hr := mul_le_mul_of_nonneg_left (slice_cap P M u)
    (show 0 ≤ chi*(1-chi) by norm_num [chi])
  simp only [leak,Draw.sub,Draw.const,Draw.sum]
  linarith only [hp,hr,h]

/-- Both masks retain the same norm coefficient (eq:merged). -/
theorem merged (P : Projectors F ι) (M : POVM F ι) (m : Masks F) :
    (1-chi)^3*leak P M u ≤
    m.coupled.E (fun z => leak (HS.coarse P z.1) (localPOVM M z.2) u) := by
  have h := mul_le_mul_of_nonneg_left (first_leak P M u m)
    (show 0 ≤ 1-chi by norm_num [chi])
  rw [pow_succ',mul_assoc]
  refine h.trans_eq ?_
  simp only [Masks.coupled,Masks.random,Draw.bind_E,Draw.product_E,second_leak,Draw.scale]

end Leakage
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:jointM. On a fixed batch report
the negative cross term is the squared norm of the mean wrong projection. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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

/-- Projection onto any other value (eq:jointM). -/
def wrong (x : A) := 1 - right P a x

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

end Leakage
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costreuse.tex, improved numerator in costweighted.tex, eq:jointM. At a fixed
report discard equal slots before charging wrong outcomes. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
local notation "U₁₂" => (Draw.uniform (Fin 12))
variable (M : Fin 12 → POVM Seven ι) (b : Digest) (r : A → Fin 12)

/-- Average energy of the wrong-answer projections (eq:jointM). -/
def paid := p.E (fun x => N₂ (wrong P a x *ᵥ u))

/-- Mean of the wrong-answer vectors (eq:jointM). -/
def debit := p.mean (fun x => wrong P a x *ᵥ u)

/-- Bound the leakage charge while retaining four times the energy of the mean as a deduction
(eq:jointM). -/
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

end Leakage
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:jointM. The operator I−B_h at a
fixed batch question, averaged over the slot and the private line draw. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
variable [DecidableEq ι] (p : Draw A) (P : A → Projectors Seven ι)
  (u : ι → ℂ)
variable (M : Fin 12 → POVM Seven ι) (r : A → Fin 12)
variable (Q : Projectors Digest ι)

/-- Joint projection onto a fixed digest and an inconsistent local readout (eq:jointM). -/
def err (b : Digest) (x : A) := wrong P (b ∘ r) x * Q.E b

/-- Total failure operator averaged over the local test given the digest (eq:jointM). -/
def penalty := ∑ b, mix p.w (err P r Q b)

omit [Fintype A] in
/-- Each inconsistent readout with a fixed digest is an orthogonal event (eq:jointM). -/
lemma err_orth (h : Apart P Q) (b : Digest) (x : A) : Orth (err P r Q b x) := by
  exact (wrong_orth P (b ∘ r) x).joint (HS.orth Q b)
    ((Commute.one_right _).sub_right (h b x (b (r x)))).symm.eq

/-- Summed failure mass gives the quadratic form of the penalty (eq:jointM). -/
lemma paid_sum (h : Apart P Q) :
    ∑ b, paid p P (b ∘ r) (Q.E b *ᵥ u) = ip u (penalty p P r Q *ᵥ u) := by
  have e (b : Digest) (x : A) : N₂ (wrong P (b ∘ r) x *ᵥ Q.E b *ᵥ u) =
      ip u (err P r Q b x *ᵥ u) := by
    rw [mulVec_mulVec]; exact (err_orth P r Q h b x).energy u
  simp only [paid,Draw.E,e,penalty,mix,sum_mulVec,ip_sum_r,smul_mulVec,ip_smul_r]

/-- The mean wrong vector stays in the selected digest block (eq:jointM). -/
lemma debit_block (h : Apart P Q) (b : Digest) :
    Q.E b *ᵥ debit p P (b ∘ r) (Q.E b *ᵥ u) = debit p P (b ∘ r) (Q.E b *ᵥ u) := by
  have e (x : A) := commute_apply (Q.E b *ᵥ u) (D:=Q.E b) (E:=wrong P (b ∘ r) x)
    ((Commute.one_right _).sub_right (h b x (b (r x))))
  simp only [debit,Draw.mean,mulVec_sum,Matrix.mulVec_smul,e,(HS.orth Q b).applied]

/-- Orthogonal digest blocks give the squared norm of the full penalty action (eq:jointM). -/
lemma debit_sum (h : Apart P Q) :
    ∑ b, N₂ (debit p P (b ∘ r) (Q.E b *ᵥ u)) = N₂ (penalty p P r Q *ᵥ u) := by
  rw [direct Q _ (debit_block p P u r Q h)]
  simp only [debit,Draw.mean,penalty,mix,sum_mulVec,smul_mulVec,mulVec_mulVec,err]

end Leakage
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costreuse.tex. Sum out the report PVM in the improved operator numerator of
costweighted.tex, eq:jointM. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
variable [DecidableEq ι] (p : Draw A) (P : A → Projectors Seven ι)
  (u : ι → ℂ)
local notation "U₁₂" => (Draw.uniform (Fin 12))
variable (M : Fin 12 → POVM Seven ι) (r : A → Fin 12)
variable (Q : Projectors Digest ι)

/-- The conditional private choices may depend on the sampled slot (eq:jointM). -/
theorem upper (h : Apart P Q)
    (g : ∀ b j c, Commute (Q.E b) ((M j).E c))
    (hm : ∀ (b : Digest) v,
      (U₁₂).E (fun j => ip v (v-(M j).E (b j) *ᵥ v)) = paid p P (b ∘ r) v) :
    bill p P u M r ≤ numerator*ip u (penalty p P r Q *ᵥ u) -
    4*N₂ (penalty p P r Q *ᵥ u) := by
  rw [← erase_bill p P u M r Q h g]
  refine (sum_le_sum fun b _ => claim p P (b ∘ r) (Q.E b *ᵥ u) M b r (hm b)).trans_eq ?_
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,paid_sum p P u r Q h,
    debit_sum p P u r Q h]

end Leakage
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costreuse.tex. Apply the fixed-report estimate to
a hidden slot followed by the appropriate private line sampler. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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

/-- Input to the one-sided estimates. On a joint system the scalar projectors act on one tensor
factor (sec:reuse). -/
structure Scan (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] where
  lines : Point F → Draw (Line F)
  P : Point F → Line F → Projectors F ι

namespace Scan
variable [DecidableEq ι] (S : Scan F ι) (u : ι → ℂ)
  (f : Fin 12 → Point F) (k : Fin 12 → FunctionSet F) (Q : Projectors Digest ι)
local notation "U₁₂" => (Draw.uniform (Fin 12))

/-- Point measurement with the private line averaged out (sec:reuse). -/
def M (z : Point F) := avg (S.lines z) (S.P z)

/-- Sample a uniform slot and then a line through its point (sec:reuse). -/
def hidden := (U₁₂).bind fun i => (S.lines (f i)).map (i,·)

/-- Hash the projective readout on the selected line (sec:reuse). -/
def firstP (x : Fin 12 × Line F) := HS.coarse (S.P (f x.1) x.2) (k x.1)

/-- Hash the averaged point measurement at the second slot (sec:reuse). -/
def secondM (i : Fin 12) := localPOVM (S.M (f i)) (k i)

/-- Failure effect of the report against the hidden slot (sec:reuse). -/
def loss := penalty (S.hidden f) (S.firstP f k) Prod.fst Q

/-- Require the report to commute with every scalar line measurement (sec:reuse). -/
def free := ∀ b z w c, Commute (Q.E b) ((S.P z w).E c)

/-- The second slot failure for a fixed report is its hidden line cost (sec:reuse). -/
lemma equal_wrong (b : Digest) (v : ι → ℂ) :
    (U₁₂).E (fun j => ip v (v-(S.secondM f k j).E (b j) *ᵥ v)) =
    paid (S.hidden f) (S.firstP f k) (b ∘ Prod.fst) v := by
  simp only [secondM,M,avg_wrong,paid,hidden,Draw.bind_E,Draw.map_E]
  rfl

/-- Expected bill for the given points and hash functions (sec:reuse). -/
def debt := bill (S.hidden f) (S.firstP f k) u (S.secondM f k) Prod.fst

/-- Bound the bill by the report loss with its quadratic correction (sec:reuse). -/
theorem debt_bound (h : S.free Q) :
    S.debt u f k ≤ numerator*ip u (S.loss f k Q *ᵥ u) - 4*N₂ (S.loss f k Q *ᵥ u) :=
  upper (S.hidden f) (S.firstP f k) u (S.secondM f k) _ Q
    (fun b x c => coarse_comm _ _ (h b (f x.1) x.2) c)
    (fun b j c => avg_comm _ _ _ (h b (f j)) c) (S.equal_wrong f k)

end Scan
end Leakage
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costreuse.tex. Average over the actual tag law
only after summing out the report, retaining the pair domination. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
namespace Scan
variable [DecidableEq ι] (S : Scan F ι) (u : ι → ℂ)
  (f : Fin 12 → Point F) (k : Fin 12 → FunctionSet F) (Q : Projectors Digest ι)
local notation "U₁₂" => (Draw.uniform (Fin 12))
variable (x y : Point F)

/-- Leakage before hashing, averaged over the first private line (sec:reuse). -/
def original := (S.lines x).E fun w => leak (S.P x w) (S.M y) u

/-- Leakage after applying the two slot hashes (sec:reuse). -/
def hashed (a b : FunctionSet F) :=
  (S.lines x).E fun w => leak (HS.coarse (S.P x w) a) (localPOVM (S.M y) b) u

/-- Expand the bill as an average over two uniform slot indices (sec:reuse). -/
lemma expand :
    S.debt u f k = (U₁₂).E fun i => (U₁₂).E fun j =>
      if i = j then 0 else S.hashed u (f i) (f j) (k i) (k j) := by
  simp only [debt,bill,hidden,Draw.bind_E,Draw.map_E]
  refine Draw.cong _ fun i => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun j => ?_
  by_cases h : i = j
  · simp only [if_pos h,Draw.const]
  simp only [if_neg h]; rfl

/-- Retain the cubic collision discount when removing the hashes (sec:reuse). -/
lemma lower (m : Masks F) :
    (1-chi)^3*S.original u x y ≤ m.coupled.E (fun z => S.hashed u x y z.1 z.2) := by
  rw [original,← Draw.scale]
  unfold hashed
  rw [Draw.flip]
  exact Draw.mono _ fun w => merged u _ _ m
variable [Field F] (b : Codes.Bundle F)
local notation "Pts" => (Draw.uniform (Point F))
open Curve

/-- The quadratic form of the original operator M = Q_L + D(C) (sec:reuse). -/
def amount := (Pts).E fun z => (Pts).E fun t => S.original u z t

/-- Average the bill under the actual batch law (sec:reuse). -/
def due := (bunch F b.law).E fun t => S.debt u (member b.slots t) (b.hash t.2.2)

/-- The batch bill covers the discounted original leakage (sec:reuse). -/
theorem floor (m : Masks F) (h : m.Fits b) :
    denominator*S.amount u ≤ S.due u b := by
  have e := pair_floor b m h (S.hashed u)
    (fun _ _ _ _ => Draw.nn _ fun _ => leak_nn ..)
  simp only [due,expand]
  refine le_trans ?_ e
  rw [denominator,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num [Prism.factor])
  simp only [amount,← Draw.scale]
  exact Draw.mono _ fun z => Draw.mono _ fun t => S.lower u z t m

end Scan
end Leakage
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:jointM with the replacements of
costreuse.tex. Keep the operator square after averaging all questions. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
namespace Scan
open Curve
variable [DecidableEq ι] [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)

/-- Report failure effect at a fixed batch question (eq:jointM). -/
def missAt (t : Batch F) := S.loss (member b.slots t) (b.hash t.2.2) (Q t)

/-- I−B_h for a hidden slot and a full batch response (eq:jointM). -/
def miss := mix (bunch F b.law).w (S.missAt b Q)

/-- Upper bound the mean bill while retaining the square of the mean failure (eq:jointM). -/
lemma ceiling (g : ∀ t, S.free (Q t)) :
    S.due u b ≤ numerator * ip u (S.miss b Q *ᵥ u) - 4*N₂ (S.miss b Q *ᵥ u) := by
  let p := bunch F b.law
  have h : S.due u b ≤ p.E (fun t => numerator * ip u (S.missAt b Q t *ᵥ u)
      - 4*N₂ (S.missAt b Q t *ᵥ u)) :=
    p.mono fun t => S.debt_bound u _ _ _ (g t)
  rw [p.sub,p.scale,p.scale] at h
  refine h.trans ?_
  rw [miss,apply_mix,Draw.mean_ip]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (p.jensen _) (by norm_num))

/-- Costreuse numerator, 12-slot factor, prism domination and three collision factors. Valid on
every input, including unnormalized ones (eq:jointM). -/
theorem joint (g : ∀ t, S.free (Q t)) (m : Masks F) (h : m.Fits b) :
    denominator*S.amount u ≤ numerator*ip u (S.miss b Q *ᵥ u) - 4*N₂ (S.miss b Q *ᵥ u) :=
  (S.floor u b m h).trans (S.ceiling u b Q g)

end Scan
end Leakage
end MIPStar.GapFormal.Dim17
end
