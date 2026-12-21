import Connes.GapFormal.HiddenSlots

/-! Dinur/paper/costshort.tex eq:merged. Squared norms of sums
after coarsening a vector family to seven bits. -/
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

/-- Move a sum in the first argument through the real inner product. -/
lemma ip_sum_left (v : A → ι → ℂ) (u : ι → ℂ) :
    ip (∑ i, v i) u = ∑ i, ip (v i) u := by
  rw [ip_sym,ip_sum_r]
  exact sum_congr rfl fun i _ => ip_sym ..

/-- Expand the squared norm of a finite sum into ordered pairings. -/
lemma sum_sq (v : A → ι → ℂ) :
    N₂ (∑ i, v i) = ∑ i, ∑ j, ip (v i) (v j) := by
  rw [← ip_self,ip_sum_left]
  simp only [ip_sum_r]

variable (k : FunctionSet F) (v : F → ι → ℂ)
/-- Collect vectors having the same seven-bit output. -/
def gather (d : Seven) := ∑ x, if k x = d then v x else 0

omit [Fintype F] in
/-- Only equal compressed labels contribute to the grouped pairing. -/
lemma fold (x y : F) :
    (∑ d, ip (if k x = d then v x else 0) (if k y = d then v y else 0)) =
    hit k x y*ip (v x) (v y) := by
  rw [sum_eq_single (k x)]
  · by_cases h : k y = k x <;> simp [hit,h,ip]
  · intro d _ ne
    simp [ne.symm,ip]
  · simp

/-- Expand compressed energy as a sum over colliding pairs. -/
lemma compressed :
    ∑ d, N₂ (gather k v d) = ∑ x, ∑ y, hit k x y*ip (v x) (v y) := by
  simp only [gather,sum_sq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => fold k v x y

variable (m : Masks F)

/-- Compute the mean grouped energy at a fixed shared coefficient. -/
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

end

/-! Fix a fine block and
average the two collision indicators with its common value. Retain
the negative square of all other blocks until the final inequality. -/
section
variable (m : Masks F) (v : F → ι → ℂ) (x : F)

omit [Fintype F] in
/-- Every readout agrees with itself. -/
lemma self (k : FunctionSet F) : hit k x x = 1 := if_pos rfl

omit [Fintype F] in
/-- Squaring a collision indicator leaves it unchanged. -/
lemma square (k : FunctionSet F) (y : F) : hit k x y * hit k x y = hit k x y := by
  unfold hit; split <;> norm_num

/-- Pairing against zero on the right vanishes. -/
lemma iz (a : ι → ℂ) : ip a 0 = 0 := by simp [ip]
/-- Pairing against zero on the left vanishes. -/
lemma zi (a : ι → ℂ) : ip 0 a = 0 := by rw [ip_sym,iz]

/-- Remove one selected vector from its indexed family. -/
def other (y : F) := if y = x then 0 else v y
/-- Retain only the selected vector of a family. -/
def main (y : F) := if y = x then v y else 0

/-- Average two collision indicators on the nonselected components. -/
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

/-- Sum the vectors whose readout agrees with a distinguished input. -/
def block (k : FunctionSet F) := ∑ y, hit k x y • v y

/-- Exact second moment of a block singled out by its compressed label. -/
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

/-- Bound that moment using the individual energies and the total vector. -/
theorem first :
    m.random.E (fun k => N₂ (block v x k)) ≤
    (1-chi)^2*N₂ (v x)+chi*N₂ (∑ y, v y) + chi*(1-chi)*(∑ y, N₂ (v y)) := by
  rw [first_exact]
  exact sub_le_self _ (mul_nonneg (by norm_num [chi]) (sq_nonnegative _))

end

/-! Leakage is evaluated on arbitrary
unnormalized vectors, including vectors conditioned on a remote outcome. -/
variable [DecidableEq ι] (P : Projectors A ι) (M : POVM B ι) (u : ι → ℂ)

section

omit [DecidableEq ι] in
/-- The energy of an orthogonal projection is its quadratic form. -/
lemma energy {D : Op ι} (h : Orth D) : N₂ (D *ᵥ u) = ip u (D *ᵥ u) := by
  rw [← ip_self,ip_adj,h.star,mulVec_mulVec,h.sq]

/-- A complete projective measurement resolves the full vector norm. -/
lemma resolve : ∑ x, N₂ (P.E x *ᵥ u) = N₂ u := by
  simp only [energy u (HS.orth P _),← ip_sum_r,← sum_mulVec,P.sum,one_mulVec,ip_self]

/-- The squared norm after an effect is at most its quadratic form. -/
lemma effect {D : Op ι} (h : 0 ≤ D) (hu : D ≤ 1) :
    N₂ (D *ᵥ u) ≤ ip u (D *ᵥ u) := by
  have hm : Commute D (1-D) := (Commute.one_right D).sub_right (Commute.refl D)
  have he := hm.mul_nonneg h (sub_nonneg.mpr hu)
  rw [Matrix.mul_sub,Matrix.mul_one] at he
  have e := (Complex.nonneg_iff.mp (he.posSemidef.dotProduct_mulVec_nonneg u)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at e
  rw [← ip_self,ip_adj,h.posSemidef.isHermitian.eq,mulVec_mulVec]
  exact sub_nonneg.mp e

/-- A POVM's summed squared outputs cost at most the input energy. -/
lemma povm_cap : ∑ d, N₂ (M.E d *ᵥ u) ≤ N₂ u := by
  have h (d) : M.E d ≤ 1 := by
    rw [← M.sum_eq_one]
    exact single_le_sum (f:=M.E) (fun i _ => (M.posSemidef i).nonneg) (mem_univ d)
  refine (sum_le_sum fun d _ => effect u (M.posSemidef d).nonneg (h d)).trans_eq ?_
  rw [← ip_sum_r,← sum_mulVec,M.sum_eq_one,one_mulVec,ip_self]

/-- Pinching commutes with summing the effects. -/
lemma pinch_sum (R : B → Op ι) :
    ∑ d, HS.pinch P (R d) = HS.pinch P (∑ d, R d) := by
  simp only [HS.pinch,Matrix.mul_sum,Matrix.sum_mul]
  rw [sum_comm]

/-- Apply the same pinching to every effect of a POVM. -/
def pinched : POVM B ι where
  E d := HS.pinch P (M.E d)
  posSemidef d := (HS.pinch_pos P (M.posSemidef d).nonneg).posSemidef
  sum_eq_one := by rw [pinch_sum,M.sum_eq_one,HS.pinch_one]

/-- Quadratic form of L(P,M) in costshort.tex. -/
def leak := N₂ u - ∑ d, N₂ (HS.pinch P (M.E d) *ᵥ u)

/-- The pinched measurement has nonnegative energy loss. -/
theorem leak_nn : 0 ≤ leak P M u := sub_nonneg.mpr (povm_cap (pinched P M) u)

/-- The sum of the pinched outputs equals the original vector. -/
lemma total : ∑ d, (HS.pinch P (M.E d) *ᵥ u) = u := by
  rw [← sum_mulVec,pinch_sum,M.sum_eq_one,HS.pinch_one,one_mulVec]

end

/-! Dinur/paper/costshort.tex eq:merged and costreuse.tex. At fixed norm
coefficient, averaging the second compression gives an exact factor. -/

/-- Seven-bit leakage costs at most one minus the uniform atom times the input energy. -/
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

/-- Grouping the POVM before pinching groups the individual pinched outputs. -/
lemma gather_pinched (k : FunctionSet B) (d : Seven) :
    HS.pinch P ((localPOVM M k).E d) *ᵥ u =
    gather k (fun y => HS.pinch P (M.E y) *ᵥ u) d := by
  simp only [localPOVM,BridgeJoin.group,← pinch_sum,sum_mulVec,gather]
  apply sum_congr rfl
  intro y _
  split <;> simp [HS.pinch]

/-- At a fixed shared key the second compression multiplies leakage by one minus the collision
rate. -/
theorem second_leak (m : Masks B) (a : Nine) :
    (m.atKey a).E (fun k => leak P (localPOVM M k) u) = (1-chi)*leak P M u := by
  simp only [leak,gather_pinched,Draw.sub,Draw.const,second,total]
  ring

/-! Resolve the output of a
pinched operator into the original fine blocks. -/

/-- Matrix block of one outcome acting between two fine projections. -/
def slice (d : B) (x y : A) := P.E x *ᵥ M.E d *ᵥ P.E y *ᵥ u

/-- The diagonal slice is the corresponding pinched output block. -/
lemma at_self (d : B) (x : A) :
    slice P M u d x x = P.E x *ᵥ HS.pinch P (M.E d) *ᵥ u := by
  simp only [slice,mulVec_mulVec,HS.pinch_left,Matrix.mul_assoc]

/-- Sum over incoming labels to recover the whole outgoing block. -/
lemma at_all (d : B) (x : A) :
    ∑ y, slice P M u d x y = P.E x *ᵥ M.E d *ᵥ u := by
  simp only [slice,← mulVec_sum,← sum_mulVec,P.sum,one_mulVec]

/-- The selected collision sum gives one block of the coarsely pinched output. -/
lemma at_merge (k : FunctionSet A) (d : B) (x : A) :
    block (slice P M u d x) x k = P.E x *ᵥ HS.pinch (HS.coarse P k) (M.E d) *ᵥ u := by
  have e : P.E x * (HS.coarse P k).E (k x) = P.E x := by rw [HS.fine_coarse,if_pos rfl]
  have h : P.E x * HS.pinch (HS.coarse P k) (M.E d) =
      P.E x * M.E d * (HS.coarse P k).E (k x) := by
    calc
      _ = P.E x * ((HS.coarse P k).E (k x) * HS.pinch (HS.coarse P k) (M.E d)) := by
        rw [← Matrix.mul_assoc,e]
      _ = _ := by rw [HS.pinch_left,← Matrix.mul_assoc,← Matrix.mul_assoc,e]
  rw [mulVec_mulVec,h]
  simp only [block,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum,sum_mulVec]
  apply sum_congr rfl
  intro y _
  by_cases hy : k y = k x <;> simp [hit,hy,slice,mulVec_mulVec,Matrix.mul_assoc]

/-- All outcome slices together use at most the input energy. -/
lemma slice_cap :
    ∑ d, ∑ x, ∑ y, N₂ (slice P M u d x y) ≤ N₂ u := by
  have e (d : B) : ∑ x, ∑ y, N₂ (slice P M u d x y) =
      ∑ y, N₂ (M.E d *ᵥ P.E y *ᵥ u) := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => resolve P _
  simp only [e]
  rw [sum_comm]
  exact (sum_le_sum fun y _ => povm_cap M (P.E y *ᵥ u)).trans_eq (resolve P u)

/-! Dinur/paper/costshort.tex eq:merged for the shared-coefficient
law specified by Dinur/paper/costreuse.tex. -/

/-- The first coarsening retains at least the square of the noncollision fraction of the leakage. -/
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

/-- Both masks retain the same norm coefficient. -/
theorem merged (P : Projectors F ι) (M : POVM F ι) (m : Masks F) :
    (1-chi)^3*leak P M u ≤
    m.coupled.E (fun z => leak (HS.coarse P z.1) (localPOVM M z.2) u) := by
  have h := mul_le_mul_of_nonneg_left (first_leak P M u m)
    (show 0 ≤ 1-chi by norm_num [chi])
  rw [pow_succ',mul_assoc]
  refine h.trans_eq ?_
  simp only [Masks.coupled,Masks.random,Draw.bind_E,Draw.product_E,second_leak,Draw.scale]

/-! Dinur/paper/costbatch.tex eq:credit and costreuse.tex. Split off the
correct first block. Charge the seven-bit cap only to the wrong block. -/

/-- A pinched operator commutes with every fine projection. -/
lemma pass (x : A) (R : Op ι) :
    HS.pinch P R *ᵥ P.E x *ᵥ u = P.E x *ᵥ HS.pinch P R *ᵥ u := by
  rw [mulVec_mulVec,mulVec_mulVec,HS.pinch_left,HS.pinch_right]

/-- Separate the leakage of one projected component from its complement. -/
lemma split (x : A) :
    leak P M u = leak P M (P.E x *ᵥ u) + leak P M (u-P.E x *ᵥ u) := by
  have h := HS.orth P x
  simp only [leak,mulVec_sub,pass,h.complement,sum_sub_distrib]
  ring

/-- Resolve total leakage as the sum over the original fine blocks. -/
lemma split_all : ∑ x, leak P M (P.E x *ᵥ u) = leak P M u := by
  simp only [leak,pass,sum_sub_distrib,resolve]
  rw [sum_comm]
  simp only [resolve]

/-- Pay for leakage in the selected block using its designated outcome. -/
lemma correct (x : A) (c : B) :
    leak P M (P.E x *ᵥ u) ≤
    2*ip (P.E x *ᵥ u) (P.E x *ᵥ u - M.E c *ᵥ P.E x *ᵥ u) := by
  let v := P.E x *ᵥ u
  have hv : P.E x *ᵥ v = v := (HS.orth P x).applied u
  have h : ip v (HS.pinch P (M.E c) *ᵥ v) = ip v (M.E c *ᵥ v) := by
    have e : HS.pinch P (M.E c) *ᵥ v = P.E x *ᵥ M.E c *ᵥ v := by
      change HS.pinch P _ *ᵥ P.E x *ᵥ u = P.E x *ᵥ M.E c *ᵥ P.E x *ᵥ u
      rw [mulVec_mulVec,HS.pinch_right,mulVec_mulVec,mulVec_mulVec]
    rw [e,(HS.orth P x).reduce _ _ hv]
  have hl := sq_nonnegative (v - HS.pinch P (M.E c) *ᵥ v)
  rw [sq_sub,h] at hl
  have he := single_le_sum (f:=fun d => N₂ (HS.pinch P (M.E d) *ᵥ v))
    (fun d _ => sq_nonnegative _) (mem_univ c)
  change leak P M v ≤ 2*ip v (v-M.E c *ᵥ v)
  rw [leak,ip_sub_r,ip_self]
  linarith only [hl,he]

/-- Separate the selected block's error from the seven-bit cap on the other blocks. -/
theorem charge (N : POVM Seven ι) (x : A) (c : Seven) (eq : Prop) [Decidable eq] :
    (if eq then 0 else leak P N u) ≤
    (if eq then 0 else (1-chi)*N₂ (u-P.E x *ᵥ u)) +
    2*ip (P.E x *ᵥ u) (P.E x *ᵥ u - N.E c *ᵥ P.E x *ᵥ u) := by
  by_cases h : eq
  · rw [if_pos h,if_pos h,zero_add]
    exact (leak_nn P N _).trans (correct P N u x c)
  rw [if_neg h,if_neg h,split P N u x,add_comm]
  exact add_le_add (leak_cap P _ N) (correct P N u x c)

end Leakage
end MIPStar.GapFormal.ScalePrice
