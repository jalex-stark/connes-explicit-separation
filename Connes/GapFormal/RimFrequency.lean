import Connes.GapFormal.RimAdapt

/-! costpacked.tex. Hidden parameters for a row-three word (sec:packed). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

section
open Module Connes.Dinur Connes.Dinur.BridgePath

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)

variable [CharP F 2]
variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)

namespace Vectors

/-- Plane argument obtained from an index, position, multiplier and private vector. -/
def argument (j : Index) (i : Diag) (a : F) (v : V) :=
  Split.draw (W.basis (C.slot j i)) (C.point j i) a v

/-- First mask coordinate at the chosen incidence. -/
def first (j : Index) (i : Diag) (a : F) (v : V) : V :=
  (W.plane P d (C.slot j i)).u (W.argument j i a v)

section
omit [Fintype F] [CharP F 2] [Fintype V]

/-- Factor the nonzero multiplier out of the plane argument. -/
lemma scale (j : Index) (i : Diag) (a : F) (v : V) :
    W.argument j i a v = a • W.argument j i 1 v := by
  simp only [argument,Split.draw,one_smul]

/-- The second coordinate equals the scaled vector for the chosen index. -/
lemma last (j : Index) (i : Diag) (a : F) (v : V) :
    (W.plane P d (C.slot j i)).w (W.argument j i a v) = a • W.w j := by
  rw [plane,argument,Split.second,basis_site]
  rfl

/-- Evaluate a frequency on the chosen axis under the first mask. -/
lemma special (j : Index) (i : Diag) (a l : F) (v : V) :
    P.form (W.first P d j i a v) (l • W.w j) = l*a*d i := by
  have e := Split.diagonal (W.basis (C.slot j i)) (d ∘ C.idx (C.slot j i)) P
    (C.point j i) a l v
  rw [basis_site,Function.comp_apply,Chart.idx_point] at e
  exact e

end

omit [Fintype F] in
/-- A frequency outside the active span averages to zero. -/
lemma vanish (j : Index) (i : Diag) {a : F} (ha : a ≠ 0) {x : V}
    (hx : ¬expansion F W.w (active C.slots (C.slot j i)) x) :
    (U V).E (fun v => phase (P.form (W.first P d j i a v) x)) = 0 := by
  simp only [first,plane,argument,Split.paired]
  exact Split.outside _ _ _ _ ha (fun h => hx (W.expand _ h))

end Vectors
end

/-! Conditional bias on the sampled axis (sec:packed). -/
section
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
local notation "U" => Draw.uniform

/-- Every nonzero multiplier produces at least eleven of each bit. -/
def Balanced (d : Diag → F) :=
  ∀ a : F, a ≠ 0 → ∀ b, 11 ≤ (occurrences a b d).card

omit [Fintype F] in
/-- A field phase has absolute value one. -/
lemma phase_abs (x : F) : |phase x| = 1 := by
  unfold phase bsign
  split <;> norm_num

/-- The absolute mean is at most the mean absolute value. -/
lemma average_abs {A : Type} [Fintype A] (p : Draw A) (f : A → ℝ) :
    |p.E f| ≤ p.E (fun x => |f x|) := by
  unfold Draw.E
  exact (abs_sum_le_sum_abs _ _).trans_eq
    (sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (p.pos _)])

/-- Summing indicators counts the filtered subset. -/
lemma sum_flag {A : Type} (s : Finset A) (p : A → Prop) [DecidablePred p] :
    ∑ x ∈ s, flag (p x) = ((s.filter p).card:ℝ) := by
  have k := sum_filter p (s:=s) (fun _ => (1:ℝ))
  rw [sum_const,nsmul_eq_mul,mul_one] at k
  refine Eq.trans ?_ k.symm
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [flag,h]

omit [Fintype F] in
/-- A balanced diagonal gives each bit probability at least eleven over 54. -/
lemma min_count {d : Diag → F} (h : Balanced d) {a : F} (ha : a ≠ 0) (b : ZMod 2) :
    11/54 ≤ (U Diag).E (fun i => flag (digit (a*d i) = b)) := by
  have t : (11:ℝ) ≤ (occurrences a b d).card := by exact_mod_cast h a ha b
  unfold occurrences at t
  simp only [Draw.E,Draw.uniform,← mul_sum,Fintype.card_fin,Nat.cast_ofNat]
  rw [sum_flag _ (fun i => digit (a*d i) = b)]
  linarith only [t]

omit [Fintype F] in
/-- The absolute mean phase along the chosen axis is at most sixteen over 27. -/
lemma axis {d : Diag → F} (h : Balanced d) {a : F} (ha : a ≠ 0) :
    |(U Diag).E (fun i => phase (a*d i))| ≤ 16/27 := by
  have m (x : F) : phase x = 2*flag (digit x = 0)-1 ∧
      phase x = 1-2*flag (digit x = 1) := by
    change bsign (digit x) = _ ∧ bsign (digit x) = _
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (digit x) with e|e <;>
      norm_num [e,bsign,flag]
  rw [abs_le]
  constructor
  · simp only [fun x => (m x).1,Draw.sub,Draw.scale,Draw.const]
    linarith only [min_count h ha 0]
  · simp only [fun x => (m x).2,Draw.sub,Draw.scale,Draw.const]
    linarith only [min_count h ha 1]

end

/-! Absolute bias 16/27 for each fixed nonzero scalar and index. -/
open Module Connes.Dinur Connes.Dinur.BridgePath

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)

variable [CharP F 2]

section
variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)

/-- Bound the fraction of positions shared with another assigned subset (sec:packed). -/
lemma sparse {j k : Index} (h : j ≠ k) :
    (U Diag).E (fun i => flag (C.slot j i ∈ C.slots k)) ≤ 16/27 := by
  simp only [Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,← mul_sum]
  rw [C.visit j (fun t => flag (t ∈ C.slots k)),sum_flag _ (fun t => t ∈ C.slots k),
    filter_mem_eq_inter]
  have l : (((C.slots j ∩ C.slots k).card):ℝ) ≤ 29 := by exact_mod_cast C.overlap j k h
  linarith only [l]

namespace Vectors

omit [Fintype F] in
/-- Bound the first mask bias for each fixed index and nonzero multiplier (sec:packed). -/
theorem conditional (hd : Balanced d) (j : Index) {a : F} (ha : a ≠ 0)
    {x : V} (hx : x ≠ 0) :
    |(U Diag).E (fun i => (U V).E
      (fun v => phase (P.form (W.first P d j i a v) x)))| ≤ 16/27 := by
  by_cases k : ∃ l : F, l • W.w j = x
  · obtain ⟨l,rfl⟩ := k
    have h : l ≠ 0 := fun e => hx (by rw [e,zero_smul])
    simp only [special,Draw.const]
    exact axis hd (mul_ne_zero h ha)
  by_cases g : ∃ i, expansion F W.w (active C.slots (C.slot j i)) x
  · obtain ⟨i,m⟩ := g
    obtain ⟨r,_,n,t⟩ := other_index (C.belongs j i) m k
    refine (average_abs _ _).trans (le_trans ?_ (sparse (C:=C) n.symm))
    refine Draw.mono _ fun s => ?_
    by_cases e : C.slot j s ∈ C.slots r
    · rw [yes e]
      exact (average_abs _ _).trans_eq (by simp only [phase_abs,Draw.const])
    · have he : ¬expansion F W.w (active C.slots (C.slot j s)) x :=
        fun hn => e (belongs_direction.mp (t _ (W.free _ _) hn))
      rw [vanish W P d j s ha he,abs_zero,no e]
  · simp only [fun i => vanish W P d j i ha (not_exists.mp g i),Draw.const,abs_zero]
    norm_num

end Vectors

end

/-! Exact phase average over nonzero field scalars (sec:packed). -/
section

omit [CharP F 2] in
/-- Sum over nonzero field elements by removing the zero term. -/
lemma units_total (f : F → ℝ) :
    ∑ a : Fˣ, f a.val = (∑ a, f a) - f 0 := by
  rw [eq_sub_iff_add_eq,← Fintype.sum_subtype_add_sum_subtype (fun a : F => a ≠ 0) f]
  letI : Unique {a : F // ¬a ≠ 0} :=
    ⟨⟨⟨0,not_not.mpr rfl⟩⟩,fun a => Subtype.ext (not_not.mp a.property)⟩
  rw [Fintype.sum_unique (fun i : {a : F // ¬a ≠ 0} => f i.val)]
  exact congrArg (· + f 0) ((unitsEquivNeZero (G₀:=F)).sum_comp (fun t => f t.val))

/-- Compute the mean phase of the nonzero multiples of a nonzero field element. -/
lemma units_mean (q : Fintype.card F = 2^18) {x : F} (h : x ≠ 0) :
    (U Fˣ).E (fun a => phase (a.val*x)) = -(1/262143) := by
  let l := (LinearMap.id (R:=F) (M:=F)).smulRight x
  have n : l ≠ 0 := fun e => h (by simpa [l] using DFunLike.congr_fun e 1)
  have k : (∑ a, phase (a*x)) = 0 := by
    change ∑ a, phase (l a) = _
    rw [phase_sum,BridgeFourier.bit_false n,mul_zero]
  simp only [Draw.E,Draw.uniform,← mul_sum,Fintype.card_units,q]
  rw [units_total (fun a => phase (a*x)),k,zero_mul,phase_zero]
  norm_num

/-- Bound the probability of a specified phase event over nonzero multipliers. -/
lemma unit_price (q : Fintype.card F = 2^18) (x : F) :
    (U Fˣ).E (fun a => flag (digit (a.val*x) ≠ 0)) ≤ 262144/(2*262143) := by
  have z (y : F) : flag (digit y ≠ 0) = (1-phase y)*(1/2) := by
    change flag (digit y ≠ 0) = (1-bsign (digit y))*(1/2)
    by_cases e : digit y = 0 <;> norm_num [e,flag,bsign]
  simp only [z,Draw.scale',Draw.sub,Draw.const]
  by_cases h : x = 0
  · norm_num [h,phase_zero,Draw.const]
  · rw [units_mean q h]; norm_num

end

/-! Bias of the second mask using field rather than binary zeros. -/
variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)

namespace Vectors

omit [Fintype V] in
/-- The second mask has absolute bias at most 0.43 at every nonzero frequency (sec:packed). -/
theorem frequency (q : Fintype.card F = 2^18) {x : V} (hx : x ≠ 0) :
    |(U Index).E (fun j => (U Fˣ).E
      (fun a => phase (P.form x (a.val • W.w j))))| ≤ 43/100 := by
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
  · refine (by norm_num : -(43/100:ℝ) ≤ -(1/262143)).trans ?_
    conv_lhs => rw [← (U Index).const (-(1/262143))]
    exact Draw.mono _ fun i => (k i).1
  · refine (Draw.mono _ fun i => (k i).2).trans ?_
    simp only [Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,← mul_sum]
    rw [sum_flag _ (fun j => P.form x (W.w j) = 0)]
    have y : ((zeros (P.form x) W.w).card:ℝ) ≤ 204781911 := by exact_mod_cast W.small _ h
    change (476237004:ℝ)⁻¹ * (zeros (P.form x) W.w).card ≤ _
    linarith only [y]

end Vectors

end MIPStar.GapFormal.ScalePrice.Incidence
