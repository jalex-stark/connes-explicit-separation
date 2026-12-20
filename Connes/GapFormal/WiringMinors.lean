import Connes.GapFormal.WiringTest

/-! costcircuit.tex. Six ordered minors characterize the truncated rank test. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}


open First.Slot (head independent regular)
variable {u v : V F}

/-- Vanishing of all six minors forces all cross products to agree (sec:packing). -/
lemma cross (h : minors u v = 0) (i j : Fin 4) :
    Slot.head u i * Slot.head v j = Slot.head u j * Slot.head v i := by
  have k (l m : Fin 4) (p : l < m) :
      Slot.head u l * Slot.head v m = Slot.head u m * Slot.head v l := by
    have g := congrFun h (order.symm ⟨(l,m),p⟩)
    simp only [minors,Equiv.apply_symm_apply,Pi.zero_apply] at g
    exact sub_eq_zero.mp g
  rcases lt_trichotomy i j with e|e|e
  · exact k _ _ e
  · rw [e]
  exact (k _ _ e).symm

/-- A nonzero minor characterizes independence of the two projected directions (sec:packing). -/
lemma rank : independent u v ↔ minors u v ≠ 0 := by
  constructor
  · rintro ⟨h,k⟩ e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change Slot.head u i ≠ 0 at hi
    refine k ⟨Slot.head v i / Slot.head u i,funext fun j => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm,
      cross e,mul_comm]
  · intro h
    constructor
    · intro e
      apply h
      funext i
      simp [minors,e]
    · rintro ⟨c,k⟩
      apply h
      funext i
      simp only [minors,k,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      ring

#print axioms rank
end MIPStar.GapFormal.ScalePrice.Wiring
