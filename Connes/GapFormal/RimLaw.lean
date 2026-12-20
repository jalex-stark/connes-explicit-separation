import Connes.GapFormal.RimFrequency

/-! costincidence.tex. A two-sided frequency bound for every parity. -/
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

/-- Lower bounds for both cells of every character under a law (sec:incidence). -/
def Rich {A : Type} [AddCommGroup A] [Fintype A] (p : Draw A) (k : ℝ) :=
  ∀ f : A → Bool, Parity f → Dominates p.w unif k f

/-- Express the mean sign by the frequency of the parity (sec:incidence). -/
lemma frequency_mean {A : Type} [Fintype A] (p : Draw A) (f : A → Bool) :
    p.E (fun x => sgn (f x)) = 1-2*freq p.w f := by
  conv_rhs => lhs; rw [← p.total]
  rw [Draw.E,freq,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases f i <;> norm_num [sgn]; ring

omit [Fintype F] in
/-- Turn absolute parity bias bounds into a two-sided frequency guarantee (sec:incidence). -/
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

#print axioms rich
end MIPStar.GapFormal.ScalePrice.Incidence
