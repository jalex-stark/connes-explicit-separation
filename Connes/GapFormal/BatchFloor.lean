import Connes.GapFormal.ReportCost

/-! Dinur/paper/costbatch.tex and costshort.tex. The second slot
has a POVM because its private direction has already been averaged (sec:ramp). -/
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
variable [DecidableEq ι] (p : Draw A) (P : A → Projectors F ι) (k : FunctionSet F)

/-- Average the line projectors to obtain a point POVM. -/
def avg : POVM F ι where
  E c := mix p.w fun x => (P x).E c
  posSemidef c := (mix_nn p.pos _ fun x => (P x).pos c).posSemidef
  sum_eq_one := by
    rw [mix_sum]
    simp only [Projectors.sum,mix,← sum_smul,p.total,one_smul]

/-- Coarse graining commutes with averaging over private lines. -/
lemma mean_coarse (c : Seven) :
    (localPOVM (avg p P) k).E c = mix p.w fun x => (HS.coarse (P x) k).E c := by
  simp only [localPOVM,BridgeJoin.group,avg,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,
    mix,Finset.smul_sum]
  rw [sum_comm (f:=fun x y => p.w x • (if k y = c then (P x).E y else 0))]
  apply sum_congr rfl
  intro y _
  split <;> simp

omit [DecidableEq ι] in
/-- A common commuting operator also commutes with the mean. -/
lemma mix_comm {D : Op ι} (R : A → Op ι) (h : ∀ x, Commute D (R x)) :
    Commute D (mix p.w R) := by
  unfold Commute SemiconjBy mix
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,(h _).eq]

omit [Fintype A] in
/-- Commutation survives grouping the outcomes of a measurement. -/
lemma coarse_comm (T : Projectors F ι) {D : Op ι} (h : ∀ x, Commute D (T.E x)) (c : Seven) :
    Commute D ((HS.coarse T k).E c) := by
  unfold Commute SemiconjBy
  simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split <;> [exact (h i).eq; simp]

/-- The hashed average commutes with every common commuting operator. -/
lemma avg_comm {D : Op ι} (h : ∀ x i, Commute D ((P x).E i)) (c : Seven) :
    Commute D ((localPOVM (avg p P) k).E c) := by
  rw [mean_coarse]
  exact mix_comm p _ fun x => coarse_comm k _ (h x) c

/-- Failure on the averaged POVM is the mean of the line failure forms. -/
lemma avg_wrong (c : Seven) (u : ι → ℂ) :
    ip u (u-(localPOVM (avg p P) k).E c *ᵥ u) =
    p.E fun x => N₂ ((1-(HS.coarse (P x) k).E c) *ᵥ u) := by
  simp only [mean_coarse,mix,sum_mulVec,smul_mulVec,ip_sub_r,ip_sum_r,ip_smul_r,
    sub_mulVec,one_mulVec,ip_self,(HS.orth _ _).complement,(HS.orth _ _).energy,p.sub,
    p.const]
  rfl

end

/-! Dinur/paper/costreuse.tex. Sum out the report PVM in the improved operator numerator of
costweighted.tex, eq:jointM. -/
section
variable [DecidableEq ι] (p : Draw A) (P : A → Projectors Seven ι)
  (u : ι → ℂ)
local notation "U₁₂" => (Draw.uniform (Fin 12))

variable (M : Fin 12 → POVM Seven ι) (r : A → Fin 12)
variable (Q : Projectors Digest ι)

/-- Summing over the commuting report projectors recovers the full bill. -/
lemma erase_bill (h : Apart P Q)
    (g : ∀ b j c, Commute (Q.E b) ((M j).E c)) :
    ∑ b, bill p P (Q.E b *ᵥ u) M r = bill p P u M r := by
  simp only [bill,← Draw.sum]
  refine p.cong fun x => Draw.cong _ fun j => ?_
  by_cases e : r x = j
  · simp only [if_pos e,sum_const_zero]
  simp only [if_neg e]
  exact erase _ _ _ Q (fun b => h b x) (fun b => g b j)

/-- The conditional private choices may depend on the sampled slot. -/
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

end

/-! Apply the fixed-report estimate to
a hidden slot followed by the appropriate private line sampler (sec:reuse). -/
section

/-- Input to the one-sided estimates. On a joint system the scalar projectors act on one tensor
factor. -/
structure Scan (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] where
  lines : Point F → Draw (Line F)
  P : Point F → Line F → Projectors F ι

namespace Scan
variable [DecidableEq ι] (S : Scan F ι) (u : ι → ℂ)
  (f : Fin 12 → Point F) (k : Fin 12 → FunctionSet F) (Q : Projectors Digest ι)
local notation "U₁₂" => (Draw.uniform (Fin 12))

/-- Point measurement with the private line averaged out. -/
def M (z : Point F) := avg (S.lines z) (S.P z)

/-- Sample a uniform slot and then a line through its point. -/
def hidden := (U₁₂).bind fun i => (S.lines (f i)).map (i,·)

/-- Hash the projective readout on the selected line. -/
def firstP (x : Fin 12 × Line F) := HS.coarse (S.P (f x.1) x.2) (k x.1)

/-- Hash the averaged point measurement at the second slot. -/
def secondM (i : Fin 12) := localPOVM (S.M (f i)) (k i)

/-- Failure effect of the report against the hidden slot. -/
def loss := penalty (S.hidden f) (S.firstP f k) Prod.fst Q

/-- Require the report to commute with every scalar line measurement. -/
def free := ∀ b z w c, Commute (Q.E b) ((S.P z w).E c)

/-- The second slot failure for a fixed report is its hidden line cost. -/
lemma equal_wrong (b : Digest) (v : ι → ℂ) :
    (U₁₂).E (fun j => ip v (v-(S.secondM f k j).E (b j) *ᵥ v)) =
    paid (S.hidden f) (S.firstP f k) (b ∘ Prod.fst) v := by
  simp only [secondM,M,avg_wrong,paid,hidden,Draw.bind_E,Draw.map_E]
  rfl

/-- Expected bill for the given points and hash functions. -/
def debt := bill (S.hidden f) (S.firstP f k) u (S.secondM f k) Prod.fst

/-- Bound the bill by the report loss with its quadratic correction. -/
theorem debt_bound (h : S.free Q) :
    S.debt u f k ≤ numerator*ip u (S.loss f k Q *ᵥ u) - 4*N₂ (S.loss f k Q *ᵥ u) :=
  upper (S.hidden f) (S.firstP f k) u (S.secondM f k) _ Q
    (fun b x c => coarse_comm _ _ (h b (f x.1) x.2) c)
    (fun b j c => avg_comm _ _ _ (h b (f j)) c) (S.equal_wrong f k)

end Scan

end

/-! Average over the actual tag law
only after summing out the report, retaining the pair domination (sec:reuse). -/
namespace Scan

variable [DecidableEq ι] (S : Scan F ι) (u : ι → ℂ)
  (f : Fin 12 → Point F) (k : Fin 12 → FunctionSet F) (Q : Projectors Digest ι)
local notation "U₁₂" => (Draw.uniform (Fin 12))

variable (x y : Point F)

/-- Leakage before hashing, averaged over the first private line. -/
def original := (S.lines x).E fun w => leak (S.P x w) (S.M y) u
/-- Leakage after applying the two slot hashes. -/
def hashed (a b : FunctionSet F) :=
  (S.lines x).E fun w => leak (HS.coarse (S.P x w) a) (localPOVM (S.M y) b) u

/-- Expand the bill as an average over two uniform slot indices. -/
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

/-- Retain the cubic collision discount when removing the hashes. -/
lemma lower (m : Masks F) :
    (1-chi)^3*S.original u x y ≤ m.coupled.E (fun z => S.hashed u x y z.1 z.2) := by
  rw [original,← Draw.scale]
  unfold hashed
  rw [Draw.flip]
  exact Draw.mono _ fun w => merged u _ _ m

variable [Field F] (b : Codes.Bundle F)
local notation "Pts" => (Draw.uniform (Point F))
open Curve

/-- Combine the distinct slot probability, pair bound and hash discount. -/
def denominator := (11/12)*Prism.factor*(1-chi)^3

/-- The quadratic form of the original operator M = Q_L + D(C). -/
def amount := (Pts).E fun z => (Pts).E fun t => S.original u z t

/-- Average the bill under the actual batch law. -/
def due := (bunch F b.law).E fun t => S.debt u (member b.slots t) (b.hash t.2.2)

/-- The batch bill covers the discounted original leakage. -/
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
end MIPStar.GapFormal.ScalePrice
