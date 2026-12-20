import Connes.GapFormal.FirstFour

/-! costfirst.tex. Cubic selectors and the four-root legality test. -/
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


/-- Polynomial vanishing on the four legal symbols (sec:intermediate). -/
def phi (x : F) := x^4+x

omit [Fintype F] [CharP F 2] in
/-- Squaring fixes an embedded bit (sec:intermediate). -/
lemma from_bit (a : Bit) : (↑₂ a)^2 = ↑₂ a := by
  rcases binary a with h|h <;> simp [h]

omit [Algebra (ZMod 2) F] [Fintype F] in
/-- Composing the second-bit extractor with itself gives the legality polynomial
(sec:intermediate). -/
lemma low_low (x : F) : Root.low (Root.low x) = phi x := by
  have h : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  unfold Root.low phi
  linear_combination (x^3+x^2)*h

omit [Fintype F] in
/-- Every element fixed by squaring is an embedded bit (sec:intermediate). -/
lemma is_bit {x : F} (h : Root.low x = 0) : ∃ a : Bit, ↑₂ a = x := by
  rw [show Root.low x = x*(x+1) by unfold Root.low; ring] at h
  rcases mul_eq_zero.mp h with k|k
  · exact ⟨0,by rw [k,map_zero]⟩
  exact ⟨1,by rw [map_one]; exact add_right_cancel ((cancel _).trans k.symm)⟩

namespace Root
variable (r : Root F)
omit [Fintype F]

/-- Express a symbol by packing its binary coordinates (sec:intermediate). -/
lemma sym_pack (a : Fin 4) : r.sym a = r.pack (code a) := rfl

/-- All packed symbols are roots of the legality polynomial (sec:intermediate). -/
lemma vanishes (a : Digit) : phi (r.pack a) = 0 := by
  rw [← low_low,pack_low,low,from_bit,cancel]

/-- The roots are precisely the embedded four symbols (sec:intermediate). -/
lemma legal (x : F) : phi x = 0 ↔ ∃ a, r.sym a = x := by
  constructor
  · intro h
    have u : low (low x) = 0 := (low_low x).trans h
    obtain ⟨b,k⟩ := is_bit u
    have i : low (r.high x) = 0 := by
      have s : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
      unfold high
      rw [← k,low,add_sq,mul_pow,from_bit]
      change _ = 0
      have j : x^2+x = ↑₂ b := k.symm
      linear_combination j + ↑₂ b * r.relation +
        (x*(r.val*↑₂ b)+↑₂ b)*s
    obtain ⟨a,e⟩ := is_bit i
    refine ⟨code.symm ![a,b],?_⟩
    rw [sym_pack,Equiv.apply_symm_apply,pack]
    change ↑₂ a + r.val*↑₂ b = x
    rw [e,k,high,add_assoc,cancel,add_zero]
  · rintro ⟨a,rfl⟩
    exact r.vanishes _

/-- Use the cube of the difference to select equality of two legal symbols (sec:intermediate). -/
lemma select (a b : Fin 4) : 1+(r.sym a+r.sym b)^3 = if a = b then 1 else 0 := by
  by_cases k : a = b
  · rw [if_pos k,k,cancel]; norm_num
  rw [if_neg k]
  have h : r.sym a+r.sym b ≠ 0 := by
    intro h
    exact k (r.sym.injective (add_right_cancel (h.trans (cancel _).symm)))
  apply (mul_eq_zero.mp (show (r.sym a+r.sym b)*(1+(r.sym a+r.sym b)^3) = 0 from ?_)).resolve_left h
  rw [show ∀ x : F, x*(1+x^3) = phi x by intro x; unfold phi; ring]
  rw [sym_pack,sym_pack,← pack_add,vanishes]

#print axioms legal
#print axioms select
end Root
end MIPStar.GapFormal.ScalePrice.First
