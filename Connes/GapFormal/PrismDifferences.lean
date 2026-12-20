import Connes.GapFormal.PrismOrder

/-! Dinur/paper/costreuse.tex. The twelve base residues in increasing
order. The 132 differences are distinct, and their 22nd powers belong
to six classes that remain distinct after raising to 1986. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Twelve fixed residues in the base block (sec:reuse). -/
def points : Slot → P :=
  ![0,1,38128,59398,67330,105999,123325,156064,159392,172574,179224,249330]
/-- Oriented difference between two base positions (sec:reuse). -/
def diff (i j : Slot) := points i - points j

/-- Distinct positions have nonzero difference (sec:reuse). -/
lemma distinct : ∀ i j : Slot, i ≠ j → diff i j ≠ 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- An ordered nonzero difference determines both base positions (sec:reuse). -/
lemma unique : ∀ i j k l : Slot, i ≠ j → diff i j = diff k l → i = k ∧ j = l := by
  decide +kernel

/-- Six classes for the twenty-second powers of the ordered differences (sec:reuse). -/
def color : Fin 6 → P := ![1,34025,59621,64131,174640,244319]
/-- Enumerate the six possible classes of every nonzero ordered difference (sec:reuse). -/
lemma covers : ∀ i j : Slot, i ≠ j → ∃ r : Fin 6, diff i j^22 = color r := by
  decide +kernel

/-- Raising to the cycle length distinguishes the classes (sec:reuse). -/
lemma separate : ∀ i j : Fin 6, color i^1986 = color j^1986 → i = j := by
  decide +kernel

/-- A dilation shifts the powered difference by the corresponding cycle multiplier (sec:reuse). -/
lemma rotate (x : P) (a : Cycle) : (unit^a.val*x)^22 = turn^a.val*x^22 := by
  rw [mul_pow,pow_right_comm,relation]

/-- A dilated nonzero difference determines the cycle and both positions (sec:reuse). -/
theorem recover {a b : Cycle} {i j k l : Slot} (u : i ≠ j) (v : k ≠ l)
    (h : unit^a.val*diff i j = unit^b.val*diff k l) :
    a = b ∧ i = k ∧ j = l := by
  obtain ⟨r,hr⟩ := covers i j u
  obtain ⟨s,hs⟩ := covers k l v
  have e := congrArg (fun x => x^22) h
  dsimp only at e
  rw [rotate,rotate,hr,hs] at e
  have f := congrArg (fun x => x^1986) e
  dsimp only at f
  rw [mul_pow,mul_pow,pow_right_comm turn a.val 1986,pow_right_comm turn b.val 1986,
    period,one_pow,one_pow,
    one_mul,one_mul] at f
  have r_eq := separate r s f
  subst s
  have z : color r ≠ 0 := hr ▸ pow_ne_zero 22 (distinct i j u)
  have m := different (mul_right_cancel₀ z e)
  subst b
  exact ⟨rfl,unique i j k l u (mul_left_cancel₀ (pow_ne_zero _ (by decide : unit ≠ 0)) h)⟩

#print axioms unique
#print axioms covers
#print axioms separate
#print axioms recover
end MIPStar.GapFormal.ScalePrice.Prism
