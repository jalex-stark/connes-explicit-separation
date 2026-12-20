import Connes.GapFormal.RimRoll

/-! costpacked.tex. Conditional bias on the sampled axis. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable {F : Type} [Field F] [Fintype F] [CharP F 2]
local notation "U" => Draw.uniform

/-- Every nonzero multiplier produces at least eleven of each bit (sec:packed). -/
def Balanced (d : Diag → F) :=
  ∀ a : F, a ≠ 0 → ∀ b, 11 ≤ (occurrences a b d).card

omit [Fintype F] in
/-- A field phase has absolute value one (sec:packed). -/
lemma phase_abs (x : F) : |phase x| = 1 := by
  unfold phase bsign
  split <;> norm_num

/-- The absolute mean is at most the mean absolute value (sec:packed). -/
lemma average_abs {A : Type} [Fintype A] (p : Draw A) (f : A → ℝ) :
    |p.E f| ≤ p.E (fun x => |f x|) := by
  unfold Draw.E
  exact (abs_sum_le_sum_abs _ _).trans_eq
    (sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (p.pos _)])

/-- Summing indicators counts the filtered subset (sec:packed). -/
lemma sum_flag {A : Type} (s : Finset A) (p : A → Prop) [DecidablePred p] :
    ∑ x ∈ s, flag (p x) = ((s.filter p).card:ℝ) := by
  have k := sum_filter p (s:=s) (fun _ => (1:ℝ))
  rw [sum_const,nsmul_eq_mul,mul_one] at k
  refine Eq.trans ?_ k.symm
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [flag,h]

omit [Fintype F] in
/-- A balanced diagonal gives each bit probability at least eleven over 54 (sec:packed). -/
lemma min_count {d : Diag → F} (h : Balanced d) {a : F} (ha : a ≠ 0) (b : ZMod 2) :
    11/54 ≤ (U Diag).E (fun i => flag (digit (a*d i) = b)) := by
  have t : (11:ℝ) ≤ (occurrences a b d).card := by exact_mod_cast h a ha b
  unfold occurrences at t
  simp only [Draw.E,Draw.uniform,← mul_sum,Fintype.card_fin,Nat.cast_ofNat]
  rw [sum_flag _ (fun i => digit (a*d i) = b)]
  linarith only [t]

omit [Fintype F] in
/-- The absolute mean phase along the chosen axis is at most sixteen over 27 (sec:packed). -/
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

#print axioms axis
#print axioms average_abs
end MIPStar.GapFormal.ScalePrice.Incidence
