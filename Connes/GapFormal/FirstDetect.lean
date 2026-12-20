import Connes.GapFormal.FirstFibre

/-! costfirst.tex. Evaluate the grid kernel on random lines from a known discrepancy. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)


local notation "Pts" => (Draw.uniform (Wide.V F))

omit [CharP F 2] [Algebra (ZMod 2) F]
variable (q : Fintype.card F = 2^18)
include q

/-- From a known nonzero value bound the zero fraction by sampling lines (sec:intermediate). -/
theorem find_zero (u : Wide.V F) (f : Wide.V F → F)
    (h : ∀ d, Degree 459 (fun t => f (Wide.shift u d t))) (k : f u ≠ 0) :
    (Pts).E (fun z => if f z = 0 then 1 else 0) ≤ 459/262143 := by
  let g (z) : ℝ := if f z = 0 then 1 else 0
  have j (d : F) : (Pts).E (fun x => g (Wide.shift u x d)) =
      (Pts).E g - (if 0 = d then (Pts).E g else 0) := by
    by_cases a : d = 0
    · simp only [a,Wide.shift,zero_smul,add_zero,g,if_neg k,Draw.const,if_true,sub_self]
    rw [if_neg (Ne.symm a),sub_zero]
    exact uniform_equiv (Wide.turn u a) g
  have z := (Pts).mono fun d => zero_bound q (h d)
    (show f (Wide.shift u d 0) ≠ 0 by simpa [Wide.shift] using k)
  change (Pts).E (fun d => (Par).E (fun t => g (Wide.shift u d t))) ≤ _ at z
  rw [Draw.flip] at z
  simp only [j,Draw.sub,Draw.const,Wide.diagonal q] at z
  change (Pts).E g ≤ _
  norm_num at z
  linarith only [z]

variable (G : (Index → F) → Wide.V F → F)
local notation "Ks" => (Draw.uniform (Index → F))

/-- Combine the random linear and polynomial tests for a discrepancy (sec:intermediate). -/
lemma double_test (x : Wide.V F) (h : ∀ a d, Degree 459 (fun t => G a (Wide.shift x d t)))
    (k : (Ks).E (fun a => if G a x = 0 then 1 else 0) = 1/262144) :
    (Ks).E (fun a => (Pts).E (fun z => if G a z = 0 then 1 else 0)) ≤ 460/262144 := by
  have m (a) : (Pts).E (fun z => if G a z = 0 then 1 else 0) ≤
      459/262143 + (1-459/262143)*(if G a x = 0 then 1 else 0) := by
    by_cases e : G a x = 0
    · rw [if_pos e,mul_one,add_sub_cancel]
      exact ((Pts).mono (g:=fun _ => 1) (fun _ => by split <;> norm_num)).trans (Draw.const ..).le
    rw [if_neg e,mul_zero,add_zero]
    exact find_zero q x (G a) (h a) e
  have l := (Ks).mono m
  rw [Draw.add,Draw.const,Draw.scale,k] at l
  exact l.trans (by norm_num)

#print axioms find_zero
#print axioms double_test
end MIPStar.GapFormal.ScalePrice.First
