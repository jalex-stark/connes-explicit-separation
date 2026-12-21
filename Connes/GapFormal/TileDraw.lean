import Connes.GapFormal.RimFrequency
import Connes.Dinur.BridgePath.Extension

/-! costincidence.tex. A two-sided frequency bound for every parity (sec:incidence). -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open Module Connes.Dinur Connes.Dinur.BridgePath

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)

variable [CharP F 2]

section

/-- Lower bounds for both cells of every character under a law. -/
def Rich {A : Type} [AddCommGroup A] [Fintype A] (p : Draw A) (k : ℝ) :=
  ∀ f : A → Bool, Parity f → Dominates p.w unif k f

/-- Express the mean sign by the frequency of the parity. -/
lemma frequency_mean {A : Type} [Fintype A] (p : Draw A) (f : A → Bool) :
    p.E (fun x => sgn (f x)) = 1-2*freq p.w f := by
  conv_rhs => lhs; rw [← p.total]
  rw [Draw.E,freq,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases f i <;> norm_num [sgn]; ring

omit [Fintype F] in
/-- Turn absolute parity bias bounds into a two-sided frequency guarantee. -/
theorem rich (P : Pairing F V) {p : Draw V} {z : ℝ} (h : 0 ≤ z)
    (k : ∀ x : V, x ≠ 0 → |p.E (fun y => phase (P.form x y))| ≤ z) :
    Rich p (1-z) := by
  intro f hf
  obtain ⟨x,rfl⟩ := P.twist.complete P.symmetric P.injective hf
  by_cases e : ∃ v, P.twist.bit x v = true
  · have nx : x ≠ 0 := by
      rintro rfl
      obtain ⟨v,hv⟩ := e
      simp [Pairing.twist,bit,digit] at hv
    have m := k x nx
    simp only [← P.value] at m
    change |p.E (fun v => sgn (P.twist.bit x v))| ≤ _ at m
    rw [frequency_mean,abs_le] at m
    constructor
    · rw [parity_half hf e]
      linarith only [m.2]
    · rw [freq_not (unif_total _),freq_not p.total,parity_half hf e]
      linarith only [m.1]
  · have a (v : V) : P.twist.bit x v = false := Bool.eq_false_iff.mpr (not_exists.mp e v)
    constructor
    · simp only [freq_zero a,mul_zero,le_refl]
    · rw [freq_not (unif_total _),freq_not p.total,freq_zero a,freq_zero a]
      linarith only [h]

end

/-! costpacked.tex. The two changes of measure on the actual hidden sampler (sec:packed). -/
section

/-- The data of a 296-label design. -/
structure Design (F V : Type) [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] where
  chart : Chart
  rows : Vectors F V chart
  d : Diag → F
  balance : Balanced d
  q : Fintype.card F = 2^18

namespace Design

/-- Construct incidence data, vectors and a balanced diagonal simultaneously. -/
theorem available (q : Fintype.card F = 2^18) (m : Fintype.card V = Fintype.card F^176947200) :
    Nonempty (Design F V) := by
  obtain ⟨C⟩ := Incidence.available
  obtain ⟨W⟩ := choose_vectors q m C
  obtain ⟨d,h⟩ := balanced q
  exact ⟨C,W,d,h,q⟩

variable (D : Design F V) (P : Pairing F V)

/-- The plane family associated to the chosen design. -/
def plane := D.rows.plane P D.d
/-- Plane argument map of the design. -/
def point := D.rows.argument
/-- Visible label assigned by the design. -/
def label := D.chart.slot
/-- First coordinate associated to a sampled design argument. -/
def u := D.rows.first P D.d
/-- Scaled vector forming the second coordinate. -/
def w (j : Index) (a : F) := a • D.rows.w j

/-- First mask law conditional on an index and nonzero scalar. -/
def left (j : Index) (a : Fˣ) :=
  (U Diag).bind (fun i => (U V).map (D.u P j i a.val))

/-- Unconditional law of the second mask. -/
def right := (U Index).bind fun j => (U Fˣ).map (fun a => D.w j a.val)

/-- The conditional first mask has the required two-sided frequency bound. -/
theorem first_change (j : Index) (a : Fˣ) : Rich (D.left P j a) (11/27) := by
  rw [show (11:ℝ)/27=1-16/27 by norm_num]
  apply rich P (by norm_num)
  intro x hx
  simp only [left,Draw.bind_E,Draw.map_E,P.swap x]
  exact D.rows.conditional P D.d D.balance j a.ne_zero hx

include P in
/-- The unconditional second mask has the required two-sided frequency bound. -/
theorem second_change : Rich D.right (57/100) := by
  rw [show (57:ℝ)/100=1-43/100 by norm_num]
  apply rich P (by norm_num)
  intro x hx
  simp only [right,Draw.bind_E,Draw.map_E]
  exact D.rows.frequency P D.q hx

end Design

end

/-! Density of the visible third row and its conditional price (sec:packed). -/
namespace Design

variable (D : Design F V) (P : Pairing F V)

/-- Loss factor for an erroneous character. -/
def price : ℝ := 262144/(2*262143)

/-- Density bound relative to the uniform label. -/
def factor : ℝ := (296*87765811)/(476237004*54)

/-- Compare the visible label average with the uniform label average via occupancy. -/
lemma density (f : Label → ℝ) (h : ∀ t, 0 ≤ f t) (C : Chart) :
    (U Index).E (fun j => (U Diag).E fun i => f (C.slot j i)) ≤
      factor * (U Label).E f := by
  have s : ∑ j, ∑ i, f (C.slot j i) ≤ 87765811 * ∑ t, f t := by
    simp_rw [C.visit _ f]
    have g (j : Index) : ∑ t ∈ C.slots j, f t =
        ∑ t, if t ∈ C.slots j then f t else 0 := by rw [← sum_filter]; simp
    simp_rw [g]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (show ((active C.slots t).card:ℝ) ≤ 87765811 by exact_mod_cast C.bound t) (h _)
  simp only [Draw.E,Draw.uniform,← mul_sum,Fintype.card_fin,Nat.cast_ofNat,factor]
  linarith only [s]

include P in
/-- Bound the conditional disagreement cost under the sampled row law. -/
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

end MIPStar.GapFormal.ScalePrice.Incidence

/-! The private mask law and its nested expectations (sec:packed). -/
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

variable (D : Design F V) (P : Pairing F V)

/-- Private data of one mask sample. -/
abbrev Tape (F V : Type) [Field F] := Index × Diag × Fˣ × V
/-- Product of the uniform index, position, unit and complement laws. -/
def law := (U Index).product ((U Diag).product ((U Fˣ).product (U V)))

omit [CharP F 2] [Module F V] in
/-- Expand the private law as four nested expectations. -/
lemma integrate (g : Tape F V → ℝ) :
    law.E g = (U Index).E (fun j => (U Diag).E fun i => (U Fˣ).E fun a =>
      (U V).E fun x => g (j,i,a,x)) := by
  simp only [law,Draw.product_E]

/-- Visible row label selected from a tape. -/
def t (z : Tape F V) := D.label z.1 z.2.1
/-- Argument for the selected plane. -/
def s (z : Tape F V) := D.point z.1 z.2.1 z.2.2.1.val z.2.2.2
/-- First plane mask computed from the tape. -/
def left (z : Tape F V) := (D.plane P (t D z)).u (s D z)
/-- Second plane mask computed from the tape. -/
def right (z : Tape F V) := (D.plane P (t D z)).w (s D z)

/-- Factor the joint mask average into its conditional and marginal laws. -/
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

end MIPStar.GapFormal.ScalePrice.Tile
