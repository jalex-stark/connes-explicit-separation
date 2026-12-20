import Connes.GapFormal.QuadVariance

/-! costpower.tex eq:quadratic. Separate zero inspected failures from the rest. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096


variable {H T F : Type} [Fintype H] [Fintype T] [Fintype F] [Nonempty F]
  {p : Draw H} {z : T → H → F}
local notation "UF" => Draw.uniform F


/-- Bound the probability of an event supported on zero counts by two moments (eq:quadratic). -/
lemma zero_charge (V P : H → ℝ) {m : ℝ} (n : 0 ≤ m)
    (a : p.E V = m) (b : p.E (fun i => (V i)^2) ≤ m^2+m)
    (z : ∀ i, P i = 0 ∨ (P i = 1 ∧ V i = 0)) :
    m*p.E P ≤ 1-p.E P := by
  have k : 0 ≤ p.E (fun i => (1-P i)*(m+1)^2 - (2*(m+1))*V i + (V i)^2) := by
    apply p.nn
    intro i
    rcases z i with h|⟨h,g⟩
    · rw [h]
      nlinarith only [sq_nonneg (m+1-V i)]
    · rw [h,g]; norm_num
  rw [p.add,p.sub,p.scale',p.sub,p.const,p.scale,a] at k
  apply le_of_mul_le_mul_left _ (show 0 < m+1 by positivity)
  linarith only [k,b]

namespace Letters
variable (h : Letters p z) (s : H → T → T × F)
  (b : T × F → Bool)

/-- Failure indicator on a vertical fiber (eq:quadratic). -/
def miss (t : T) (a : F) := if b (t,a) then (0:ℝ) else 1

/-- Expected number of inspected failures (eq:quadratic). -/
def meanMiss := ∑ t, (UF).E (miss b t)

include h in
/-- Use the second moment to charge inspected success to mean failures (eq:quadratic). -/
lemma no_fail (hs : ∀ i t, s i t = (t,z t i)) :
    meanMiss b * p.E (fun i => hit (s i) b) ≤ 1-p.E (fun i => hit (s i) b) := by
  have ok t a : miss b t a ∈ Set.Icc (0:ℝ) 1 := by
    unfold miss
    split <;> simp
  apply zero_charge (fun i => ∑ t, miss b t (z t i)) _
    (sum_nonneg fun t _ => (UF).nn fun a => (ok t a).1) (h.first (miss b)) (h.rawMoment _ ok)
  intro i
  unfold hit
  split
  · rename_i g
    right
    refine ⟨rfl,sum_eq_zero fun t _ => ?_⟩
    exact if_pos ((hs i t) ▸ g t)
  · exact Or.inl rfl

#print axioms zero_charge
#print axioms no_fail
end Letters
end MIPStar.GapFormal.Power
