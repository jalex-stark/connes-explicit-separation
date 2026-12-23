import Connes.HalfGap.Base
import Connes.HalfGap.Game.Align
import Connes.HalfGap.Game.Chart
import Connes.HalfGap.Game.Limits
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.WideCoarse

/-! costpacked.tex. Both union bounds by comparing exponents symbolically. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal ScalePrice.Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open Module
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
variable (q : Fintype.card F = 2^18) (m : Fintype.card V = Fintype.card F^17560558)
include q m

omit [Field F] [AddCommGroup V] [Module F V] in
/-- Verify the union bound for simultaneous independence by comparing powers (sec:packed). -/
lemma independence_fee :
    (64:ℝ)*((Fintype.card F:ℝ)^16527520*(Fintype.card V:ℝ)⁻¹) ≤ 1/16 := by
  have u : (Fintype.card F:ℝ) = 2^18 := by exact_mod_cast q
  rw [m,Nat.cast_pow,u,← pow_mul,← pow_mul,← mul_assoc,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right
    (by norm_num : (64:ℝ)*16 ≤ 2^10) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

omit [Field F] [AddCommGroup V] [Module F V] in
/-- Verify the union bound on all nonzero dual frequencies by comparing powers (sec:packed). -/
lemma frequency_fee :
    (Fintype.card V:ℝ)*(2^52888064*((Fintype.card F:ℝ)⁻¹)^20498784) ≤ 1/16 := by
  have u : (Fintype.card F:ℝ) = 2^18 := by exact_mod_cast q
  rw [m,Nat.cast_pow,u,inv_pow,← pow_mul,← pow_mul,← mul_assoc,← pow_add,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,
    show (16:ℝ)=2^4 by norm_num,← pow_add]

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! costpacked.tex. A simultaneous family of vectors for every slot. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal ScalePrice.Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open Module
open ScalePrice.Incidence (dep flag union singular zeros too_many avoid_both yes no)
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
variable (q : Fintype.card F = 2^18) (m : Fintype.card V = Fintype.card F^17560558)
variable (C : Chart)

/-- The field-vector conditions, including independence within a slot (sec:packed). -/
structure Vectors (F V : Type) [Field F] [AddCommGroup V] [Module F V] (C : Chart) where
  w : Index → V
  free : ∀ t, LinearIndependent F (fun j : ↥(active C.slots t) => w j)
  common : ∀ p, ¬fault F C p w
  small : ∀ x : Dual F V, x ≠ 0 → (zeros x w).card ≤ 20498784
include m q

/-- Independence inside each of the 64 slots. -/
lemma free_prob :
    (U (Index → V)).E (fun w => flag (∃ t, dep F (active C.slots t) w)) ≤ 1/16 := by
  refine le_trans ?_ (independence_fee q m)
  rw [← show ((univ : Finset Slot).card:ℝ) = 64 by rw [card_univ,card_slot]; norm_num]
  apply union univ _ (fun t => dep F (active C.slots t))
  · exact fun _ ⟨t,h⟩ => ⟨t,mem_univ _,h⟩
  intro t _
  refine (singular F _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α:=F)
  exact pow_le_pow_right₀ h (C.bound _)

/-- Bound the chance of too many zeros for any nonzero functional (sec:packed). -/
lemma small_prob [Fintype (Dual F V)] :
    (U (Index → V)).E (fun w => flag (∃ x : Dual F V, x ≠ 0 ∧
      20498784 < (zeros x w).card)) ≤ 1/16 := by
  refine le_trans ?_ (frequency_fee q m)
  have k : (Fintype.card V:ℝ) = ↑(univ : Finset (Dual F V)).card :=
    by rw [card_univ,Connes.Dinur.BridgeFourier.dual_card]
  rw [k]
  apply union univ _ (fun x w => x ≠ 0 ∧ 20498784 < (zeros x w).card)
  · exact fun _ ⟨x,h⟩ => ⟨x,mem_univ _,h⟩
  intro x _
  by_cases h : x = 0
  · simp only [h,ne_eq,not_true_eq_false,false_and,no not_false,Draw.const]
    positivity
  · simp only [and_iff_right h]
    have e := too_many (I:=Index) 20498784 h
    rw [Fintype.card_fin] at e
    exact e

/-- Choose a vector family meeting the independence and frequency conditions (sec:packed). -/
theorem choose_vectors : Nonempty (Vectors F V C) := by
  letI := Connes.Dinur.BridgeFourier.dualEnum F V
  let bad (w : Index → V) := ∃ t, dep F (active C.slots t) w
  let err (w : Index → V) := ∃ p, fault F C p w
  have r : (U (Index → V)).E (fun w => flag (bad w ∨ err w)) ≤ 1/16+1/16 := by
    refine le_trans ?_ (add_le_add (free_prob q m C) (simultaneous q m C))
    rw [← Draw.add]
    apply Draw.mono
    intro w
    change flag (bad w ∨ err w) ≤ flag (bad w)+flag (err w)
    unfold flag
    split_ifs <;> norm_num; tauto
  obtain ⟨w,h,k⟩ := avoid_both _ _ ((add_le_add r (small_prob q m)).trans_lt (by norm_num))
  exact ⟨w,fun t => Classical.byContradiction fun e => h (.inl ⟨t,e⟩),
    fun p he => h (.inr ⟨p,he⟩),fun x hx => le_of_not_gt fun e => k ⟨x,hx,e⟩⟩

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! A frequency visible in 17 incident slots lies on the sampled axis. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Module
open ScalePrice.Incidence (expansion flag union yes no dep singular zero_mass)
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {r : ℕ}
namespace Chart
variable (C : Chart)

lemma alone (p : Block ↪ Slot) {j k : Index} (h : ∀ i, p i ∈ C.slots j)
    (g : ∀ i, p i ∈ C.slots k) : j = k := by
  by_contra ne
  let f : Block → ↥(C.slots j ∩ C.slots k) := fun i =>
    ⟨p i,mem_inter.mpr ⟨h i,g i⟩⟩
  have l := Fintype.card_le_of_injective f
    (fun _ _ e => p.injective (congrArg Subtype.val e))
  rw [Fintype.card_coe,Fintype.card_fin] at l
  exact (by decide : ¬(17:ℕ) ≤ 16) (l.trans (C.overlap j k ne))
end Chart
variable {C : Chart} (W : Vectors F V C)

lemma supported_expansion {t : Slot} {x : V}
    (g : expansion F W.w (active C.slots t) x) :
    ∃ a : Index → F, (∀ j, t ∉ C.slots j → a j = 0) ∧ imageRow a W.w = x := by
  obtain ⟨b,k⟩ := g
  refine ⟨fun j => if t ∈ C.slots j then b j else 0,fun _ n => if_neg n,?_⟩
  simp only [imageRow,ite_smul,zero_smul,← sum_filter]
  exact k

lemma common_axis (p : Block ↪ Slot) {j : Index} (h : ∀ i, p i ∈ C.slots j)
    {x : V} (hx : x ≠ 0) (g : ∀ i, expansion F W.w (active C.slots (p i)) x) :
    ∃ l : F, l • W.w j = x := by
  choose a hs e using fun i => supported_expansion W (g i)
  have s : Supported C p a := hs
  have y (i k : Block) : a i = a k := by
    by_contra l
    exact W.common p ⟨a,s,⟨i,k,l⟩,x,hx,e⟩
  refine ⟨a 0 j,?_⟩
  rw [← e 0,imageRow,sum_eq_single j]
  · intro k _ ne
    have v : ∃ i, p i ∉ C.slots k :=
      not_forall.mp (fun m => ne (C.alone p m h))
    obtain ⟨i,t⟩ := v
    rw [y 0 i,hs _ _ t,zero_smul]
  · simp

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! Enumerating each 20-set of incident slots. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset

abbrev Label := Slot

namespace Chart
variable (C : Chart)

/-- Enumerate the 20 chosen labels of an index (sec:packed). -/
def order (j : Index) : Diag ≃ ↥(C.slots j) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,C.card])).symm

/-- Label assigned to a given diagonal position (sec:packed). -/
def slot (j : Index) (i : Diag) : Label := C.order j i

/-- The chosen label activates its original index (sec:packed). -/
lemma belongs (j : Index) (i : Diag) : j ∈ active C.slots (C.slot j i) :=
  mem_filter.mpr ⟨mem_univ _,(C.order j i).property⟩

/-- Sum over the diagonal by summing over the chosen label set (sec:packed). -/
lemma visit (j : Index) (f : Label → ℝ) :
    ∑ i, f (C.slot j i) = ∑ t ∈ C.slots j, f t := by
  rw [← sum_coe_sort (C.slots j) f]
  exact (C.order j).sum_comp (fun t => f t.val)

end Chart
end MIPStar.GapFormal.HalfGap.Incidence
end

/-! costincidence.tex. The basis and diagonal at each slot. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal ScalePrice.Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open ScalePrice.Incidence (Pairing expansion)
open ScalePrice.Incidence.Split
open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)

/-- Membership in an active set is equivalent to inclusion in the assigned slots (sec:incidence). -/
lemma belongs_direction {t : Label} {j : Index} :
    j ∈ active C.slots t ↔ t ∈ C.slots j := by
  simp [active]

namespace Chart

/-- Recover the diagonal index of an incident label (sec:incidence). -/
def idx (C : Chart) (t : Label) (j : ↥(active C.slots t)) : Diag :=
  (C.order j).symm ⟨t,belongs_direction.mp j.property⟩

/-- View a diagonal position as an active index at its label (sec:incidence). -/
def point (C : Chart) (j : Index) (i : Diag) : ↥(active C.slots (C.slot j i)) :=
  ⟨j,C.belongs j i⟩

/-- The two incidence index maps undo one another (sec:incidence). -/
lemma idx_point (C : Chart) (j : Index) (i : Diag) :
    C.idx (C.slot j i) (C.point j i) = i := (C.order j).symm_apply_apply i
end Chart

namespace Vectors

/-- Index set active at a single label (sec:incidence). -/
abbrev Site (C : Chart) (t : Label) := ↥(active C.slots t)

/-- The active vectors at one label are linearly independent (sec:incidence). -/
lemma one (t : Label) : LinearIndependent F (fun j : Site C t => W.w j) := W.free t

/-- Complementary indices in an extension of the active family to a basis (sec:incidence). -/
abbrev Rest (t : Label) := ↥(Basis.sumExtendIndex (W.one t))

/-- Choose an adapted basis extending all active vectors (sec:incidence). -/
def basis (t : Label) : Basis (Site C t ⊕ W.Rest t) F V := Basis.sumExtend (W.one t)

/-- The adapted basis agrees with the sampled vectors on active indices (sec:incidence). -/
lemma basis_site (t : Label) (i : Site C t) : W.basis t (.inl i) = W.w i := by
  simp only [basis,Basis.sumExtend,Basis.reindex_apply,Equiv.symm_symm,
    Basis.extend_apply_self]
  rfl

/-- Assign an adapted plane to each label (sec:incidence). -/
def plane (t : Label) := ScalePrice.Incidence.Split.plane (W.basis t) (d ∘ C.idx t) P

/-- Membership in the active span gives an expansion using the sampled vectors (sec:incidence). -/
lemma expand (t : Label) {x : V} (h : ScalePrice.Incidence.Split.Inside (W.basis t) x) :
    expansion F W.w (active C.slots t) x := by
  obtain ⟨f,hf⟩ := h
  let a (j : Index) := if h : j ∈ active C.slots t then f ⟨j,h⟩ else 0
  refine ⟨a,?_⟩
  rw [← sum_coe_sort]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hf
  simp only [a,dif_pos i.property,basis_site]

end Vectors
end MIPStar.GapFormal.HalfGap.Incidence
end

/-! costpacked.tex. Hidden parameters for a row-three word. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal ScalePrice.Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open ScalePrice.Incidence (Pairing expansion)
open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]
variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)
namespace Vectors

/-- Plane argument obtained from an index, position, multiplier and private vector (sec:packed). -/
def argument (j : Index) (i : Diag) (a : F) (v : V) :=
  ScalePrice.Incidence.Split.draw (W.basis (C.slot j i)) (C.point j i) a v

/-- First mask coordinate at the chosen incidence (sec:packed). -/
def first (j : Index) (i : Diag) (a : F) (v : V) : V :=
  (W.plane P d (C.slot j i)).u (W.argument j i a v)

section
omit [Fintype F] [CharP F 2] [Fintype V]

/-- Factor the nonzero multiplier out of the plane argument (sec:packed). -/
lemma scale (j : Index) (i : Diag) (a : F) (v : V) :
    W.argument j i a v = a • W.argument j i 1 v := by
  simp only [argument,ScalePrice.Incidence.Split.draw,one_smul]

/-- The second coordinate equals the scaled vector for the chosen index (sec:packed). -/
lemma last (j : Index) (i : Diag) (a : F) (v : V) :
    (W.plane P d (C.slot j i)).w (W.argument j i a v) = a • W.w j := by
  rw [plane,argument,ScalePrice.Incidence.Split.second,basis_site]
  rfl

/-- Evaluate a frequency on the chosen axis under the first mask (sec:packed). -/
lemma special (j : Index) (i : Diag) (a l : F) (v : V) :
    P.form (W.first P d j i a v) (l • W.w j) = l*a*d i := by
  have e := ScalePrice.Incidence.Split.diagonal (W.basis (C.slot j i)) (d ∘ C.idx (C.slot j i)) P
    (C.point j i) a l v
  rw [basis_site,Function.comp_apply,Chart.idx_point] at e
  exact e
end

omit [Fintype F] in
/-- A frequency outside the active span averages to zero (sec:packed). -/
lemma vanish (j : Index) (i : Diag) {a : F} (ha : a ≠ 0) {x : V}
    (hx : ¬expansion F W.w (active C.slots (C.slot j i)) x) :
    (U V).E (fun v => phase (P.form (W.first P d j i a v) x)) = 0 := by
  simp only [first,plane,argument,ScalePrice.Incidence.Split.paired]
  exact ScalePrice.Incidence.Split.outside _ _ _ _ ha (fun h => hx (W.expand _ h))

end Vectors
end MIPStar.GapFormal.HalfGap.Incidence
end

/-! costpacked.tex. Absolute bias 4/5 for each fixed nonzero scalar and index. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal ScalePrice.Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open ScalePrice.Incidence (Pairing expansion flag average_abs phase_abs sum_flag yes no)
open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]
variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)
namespace Vectors

omit [Fintype F] [CharP F 2] [Fintype V] in
lemma sparse (j : Index) {x : V} (hx : x ≠ 0) (n : ¬∃ l : F, l • W.w j = x) :
    (U Diag).E (fun i => flag (expansion F W.w (active C.slots (C.slot j i)) x)) ≤ 4/5 := by
  let I := univ.filter fun i => expansion F W.w (active C.slots (C.slot j i)) x
  have l : I.card ≤ 16 := by
    by_contra! k
    have b : Fintype.card Block ≤ Fintype.card ↥I := by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact k
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le b
    let p : Block ↪ Slot := ⟨fun i => C.slot j (f i).val,fun s t e =>
      f.injective (Subtype.ext ((C.order j).injective (Subtype.ext e)))⟩
    exact n (common_axis W p (fun i => (C.order j (f i).val).property) hx
      (fun i => (mem_filter.mp (show (f i).val ∈ I from (f i).property)).2))
  simp only [Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,← mul_sum]
  rw [sum_flag _ (fun i => expansion F W.w (active C.slots (C.slot j i)) x)]
  change (20:ℝ)⁻¹ * I.card ≤ _
  have g : (I.card:ℝ) ≤ 16 := by exact_mod_cast l
  linarith only [g]

omit [Fintype F] in
/-- Bound the first mask bias for each fixed index and nonzero multiplier (sec:packed). -/
theorem conditional (hd : Balanced d) (j : Index) {a : F} (ha : a ≠ 0)
    {x : V} (hx : x ≠ 0) :
    |(U Diag).E (fun i => (U V).E
      (fun v => phase (P.form (W.first P d j i a v) x)))| ≤ 4/5 := by
  by_cases k : ∃ l : F, l • W.w j = x
  · obtain ⟨l,rfl⟩ := k
    have h : l ≠ 0 := fun e => hx (by rw [e,zero_smul])
    simp only [special,Draw.const]
    exact axis hd (mul_ne_zero h ha)
  refine (average_abs _ _).trans (le_trans ?_ (sparse W j hx k))
  refine Draw.mono _ fun i => ?_
  by_cases e : expansion F W.w (active C.slots (C.slot j i)) x
  · rw [yes e]
    exact (average_abs _ _).trans_eq (by simp only [phase_abs,Draw.const])
  · rw [vanish W P d j i ha e,abs_zero,no e]

end Vectors
end MIPStar.GapFormal.HalfGap.Incidence
end

/-! costpacked.tex. Bias of the second mask using field rather than binary zeros. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal ScalePrice.Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open ScalePrice.Incidence (Pairing zeros flag yes no units_mean sum_flag)
open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]
variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)
namespace Vectors

omit [Fintype V] in
/-- The second mask has absolute bias at most 0.388 at every nonzero frequency (sec:packed). -/
theorem frequency (q : Fintype.card F = 2^18) {x : V} (hx : x ≠ 0) :
    |(U Index).E (fun j => (U Fˣ).E
      (fun a => phase (P.form x (a.val • W.w j))))| ≤ 20498784/52888064 := by
  have h : P.form x ≠ 0 := fun e => hx (P.form.injective (e.trans (map_zero _).symm))
  have k (j : Index) :
      -(1/262143) ≤ (U Fˣ).E (fun a => phase (P.form x (a.val • W.w j))) ∧
      (U Fˣ).E (fun a => phase (P.form x (a.val • W.w j))) ≤
        flag (P.form x (W.w j) = 0) := by
    simp only [map_smul,smul_eq_mul]
    by_cases e : P.form x (W.w j) = 0
    · simp only [e,mul_zero,phase_zero,Draw.const,yes trivial]; norm_num
    · rw [units_mean q e,no e]; norm_num
  rw [abs_le]
  constructor
  · refine (by norm_num : -(20498784/52888064:ℝ) ≤ -(1/262143)).trans ?_
    conv_lhs => rw [← (U Index).const (-(1/262143))]
    exact Draw.mono _ fun i => (k i).1
  · refine (Draw.mono _ fun i => (k i).2).trans ?_
    simp only [Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,← mul_sum]
    rw [sum_flag _ (fun j => P.form x (W.w j) = 0)]
    have y : ((zeros (P.form x) W.w).card:ℝ) ≤ 20498784 := by exact_mod_cast W.small _ h
    change (52888064:ℝ)⁻¹ * (zeros (P.form x) W.w).card ≤ _
    linarith only [y]

end Vectors
end MIPStar.GapFormal.HalfGap.Incidence
end

/-! costpacked.tex. The two changes of measure on the actual hidden sampler. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal ScalePrice.Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open ScalePrice.Incidence (Pairing rich Rich)
open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]

/-- The data of a 64-label design (sec:packed). -/
structure Design (F V : Type) [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] where
  chart : Chart
  rows : Vectors F V chart
  d : Diag → F
  balance : Balanced d
  q : Fintype.card F = 2^18

namespace Design

/-- Construct incidence data, vectors and a balanced diagonal simultaneously (sec:packed). -/
theorem available (q : Fintype.card F = 2^18) (m : Fintype.card V = Fintype.card F^17560558) :
    Nonempty (Design F V) := by
  obtain ⟨C⟩ := Incidence.available
  obtain ⟨W⟩ := choose_vectors q m C
  obtain ⟨d,h⟩ := balanced q
  exact ⟨C,W,d,h,q⟩
variable (D : Design F V) (P : Pairing F V)

/-- The plane family associated to the chosen design (sec:packed). -/
def plane := D.rows.plane P D.d

/-- Plane argument map of the design (sec:packed). -/
def point := D.rows.argument

/-- Visible label assigned by the design (sec:packed). -/
def label := D.chart.slot

/-- First coordinate associated to a sampled design argument (sec:packed). -/
def u := D.rows.first P D.d

/-- Scaled vector forming the second coordinate (sec:packed). -/
def w (j : Index) (a : F) := a • D.rows.w j

/-- First mask law conditional on an index and nonzero scalar (sec:packed). -/
def left (j : Index) (a : Fˣ) :=
  (U Diag).bind (fun i => (U V).map (D.u P j i a.val))

/-- Unconditional law of the second mask (sec:packed). -/
def right := (U Index).bind fun j => (U Fˣ).map (fun a => D.w j a.val)

/-- The conditional first mask has the required two-sided frequency bound (sec:packed). -/
theorem first_change (j : Index) (a : Fˣ) : Rich (D.left P j a) (1/5) := by
  rw [show (1:ℝ)/5=1-4/5 by norm_num]
  apply rich P (by norm_num)
  intro x hx
  simp only [left,Draw.bind_E,Draw.map_E,P.swap x]
  exact D.rows.conditional P D.d D.balance j a.ne_zero hx

include P in
/-- The unconditional second mask has the required two-sided frequency bound (sec:packed). -/
theorem second_change : Rich D.right (32389280/52888064) := by
  rw [show (32389280:ℝ)/52888064=1-20498784/52888064 by norm_num]
  apply rich P (by norm_num)
  intro x hx
  simp only [right,Draw.bind_E,Draw.map_E]
  exact D.rows.frequency P D.q hx

end Design
end MIPStar.GapFormal.HalfGap.Incidence
end

/-! costpacked.tex. Density of the visible third row and its conditional price. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal ScalePrice.Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open ScalePrice.Incidence (Pairing flag unit_price)
open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]
namespace Design
variable (D : Design F V) (P : Pairing F V)

/-- Loss factor for an erroneous character (sec:packed). -/
def price : ℝ := 262144/(2*262143)

/-- Density bound relative to the uniform label (sec:packed). -/
def factor : ℝ := (64*16527520)/(52888064*20)

/-- Compare the visible label average with the uniform label average via occupancy (sec:packed). -/
lemma density (f : Label → ℝ) (h : ∀ t, 0 ≤ f t) (C : Chart) :
    (U Index).E (fun j => (U Diag).E fun i => f (C.slot j i)) ≤
      factor * (U Label).E f := by
  have s : ∑ j, ∑ i, f (C.slot j i) ≤ 16527520 * ∑ t, f t := by
    simp_rw [C.visit _ f]
    have g (j : Index) : ∑ t ∈ C.slots j, f t =
        ∑ t, if t ∈ C.slots j then f t else 0 := by rw [← sum_filter]; simp
    simp_rw [g]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (show ((active C.slots t).card:ℝ) ≤ 16527520 by exact_mod_cast C.bound t) (h _)
  simp only [Draw.E,Draw.uniform,← mul_sum,Fintype.card_fin,card_slot,Nat.cast_ofNat,factor]
  linarith only [s]

include P in
/-- Bound the conditional disagreement cost under the sampled row law (sec:packed). -/
lemma dispute (j : Index) (i : Diag) (f : V → Bool) (hf : Parity f) :
    (U Fˣ).E (fun a => (U V).E fun v => flag (f (D.point j i a.val v))) ≤ price := by
  obtain ⟨x,rfl⟩ := P.twist.complete P.symmetric P.injective hf
  rw [Draw.flip]
  conv_rhs => rw [← (U V).const price]
  refine Draw.mono _ fun v => ?_
  have k (a : Fˣ) := D.rows.scale j i a.val v
  simp only [point,k,Pairing.twist,map_smul,smul_eq_mul,bit,
    decide_eq_true_eq]
  exact unit_price D.q _

end Design
end MIPStar.GapFormal.HalfGap.Incidence
end

/-! costpacked.tex. The private mask law and its nested expectations. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Tile
open Signal (Draw)
open ScalePrice.Incidence (Pairing flag)
open Incidence hiding price
open Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
variable (D : Design F V) (P : Pairing F V)

/-- Private data of one mask sample (sec:packed). -/
abbrev Tape (F V : Type) [Field F] := Index × Diag × Fˣ × V

/-- Product of the uniform index, position, unit and complement laws (sec:packed). -/
def law := (U Index).product ((U Diag).product ((U Fˣ).product (U V)))

omit [CharP F 2] [Module F V] in
/-- Expand the private law as four nested expectations (sec:packed). -/
lemma integrate (g : Tape F V → ℝ) :
    law.E g = (U Index).E (fun j => (U Diag).E fun i => (U Fˣ).E fun a =>
      (U V).E fun x => g (j,i,a,x)) := by
  simp only [law,Draw.product_E]

/-- Visible row label selected from a tape (sec:packed). -/
def t (z : Tape F V) := D.label z.1 z.2.1

/-- Argument for the selected plane (sec:packed). -/
def s (z : Tape F V) := D.point z.1 z.2.1 z.2.2.1.val z.2.2.2

/-- First plane mask computed from the tape (sec:packed). -/
def left (z : Tape F V) := (D.plane P (t D z)).u (s D z)

/-- Second plane mask computed from the tape (sec:packed). -/
def right (z : Tape F V) := (D.plane P (t D z)).w (s D z)

/-- Factor the joint mask average into its conditional and marginal laws (sec:packed). -/
lemma sample (g : V → V → ℝ) :
    law.E (fun z => g (left D P z) (right D P z)) =
    (U Index).E fun j => (U Fˣ).E fun a =>
      (D.left P j a).E (fun x => g x (D.w j a.val)) := by
  rw [integrate]
  refine Draw.cong _ fun j => ?_
  rw [Draw.flip]
  simp only [Design.left,Draw.bind_E,Draw.map_E,right,s,t,Design.plane,Design.label,
    point,Vectors.last]
  rfl

end MIPStar.GapFormal.HalfGap.Tile
end
