import Connes.GapFormal.ScalePrice

/-! Dinur/paper/costscaleprice.tex, sec:scaleprice. Exhibit the overflow bit
and the two exact reply alphabets on the same table as the value estimates. -/
noncomputable section
namespace MIPStar.GapFormal
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

namespace Signal.Codec

/-- In sec:scaleprice, a single reserved header bit distinguishes overflow
from every valid sequence, even when its payload happens to be all zero. -/
theorem flagged {I X A : Type} [Fintype X] {d : WidthLaw I} (c : Codec d X A) (n q : ℕ) :
    ∃ E : c.Packet n q ↪ (Bool × (Fin q → Bool)),
      E none = (true,fun _ => false) ∧
      ∀ x : Fin n → X, (E (c.send q x)).1 = true ↔ q < ∑ i, d.ask (c.kind (x i)) := by
  let U := {x : Fin n → X // ∑ i, d.ask (c.kind (x i)) ≤ q}
  have w : Nonempty (U ↪ (Fin q → Bool)) := by
    rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin]
    exact c.fits_card n q
  obtain ⟨e⟩ := w
  let emit : c.Packet n q → Bool × (Fin q → Bool) :=
    fun v => v.elim (true,fun _ => false) (fun t => (false,e t))
  have h : Function.Injective emit := by
    rintro (_|x) (_|y) b
    · rfl
    · simp [emit] at b
    · simp [emit] at b
    · exact congrArg some (e.injective (congrArg Prod.snd b))
  refine ⟨⟨emit,h⟩,rfl,fun x => ?_⟩
  change (emit (c.send q x)).1 = true ↔ _
  by_cases p : ∑ i, d.ask (c.kind (x i)) ≤ q
  · simp [send,p,emit,not_lt.mpr p]
  · simp [send,p,emit,lt_of_not_ge p]

#print axioms flagged
end Signal.Codec

namespace ScalePrice
open Signal

/-- The common packet in sec:scaleprice, after the relabelling to a finite
integer game. The index of the overflow symbol uses only the first bit. -/
theorem Slot.packet_layout {X D : Type} [Fintype X] [Fintype D]
    {G : Game X X D D} {c : Codec widths X D} (s : Slot G c c) (n q a : ℕ) :
    let C := s.packet n q a
    C.nX = C.nY ∧ C.nX ≤ 2^q + 1 ∧ C.nA = 2^a ∧ C.nB = 2^a ∧
    ∃ E : Fin C.nX ↪ (Bool × (Fin q → Bool)),
      E (Fintype.equivFin (c.Packet n q) none) = (true,fun _ => false) ∧
      ∀ x : Fin n → X, (E (Fintype.equivFin (c.Packet n q) (c.send q x))).1 = true ↔
        q < ∑ i, widths.ask (c.kind (x i)) := by
  refine ⟨rfl,?_,Fintype.card_fin _,Fintype.card_fin _,?_⟩
  · change Fintype.card (c.Packet n q) ≤ _
    unfold Codec.Packet
    rw [Fintype.card_option]
    exact Nat.add_le_add_right (c.fits_card n q) 1
  obtain ⟨e,h,k⟩ := c.flagged n q
  let l := Fintype.equivFin (c.Packet n q)
  refine ⟨l.symm.toEmbedding.trans e,?_,fun x => ?_⟩
  · change e (l.symm (l none)) = _
    rwa [l.symm_apply_apply]
  · change (e (l.symm (l (c.send q x)))).1 = true ↔ _
    rw [l.symm_apply_apply]
    exact k x

#print axioms Slot.packet_layout
end ScalePrice

/-- The 4,048-trial witness of sec:scaleprice with the explicit flag, answer
alphabet sizes and separate rounded prices on the same finite table. -/
theorem scale_price_flagged :
    ∃ (X D : Type) (_ : Fintype X) (_ : Fintype D)
      (G : Game X X D D) (c : Signal.Codec ScalePrice.widths X D)
      (s : ScalePrice.Slot G c c),
      let C := s.packet 4048 2060302 1268503
      C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 ∧
      C.nX = C.nY ∧ C.nX ≤ 2^2060302 + 1 ∧ C.nA = 2^1268503 ∧ C.nB = 2^1268503 ∧
      ∃ E : Fin C.nX ↪ (Bool × (Fin 2060302 → Bool)),
        E (Fintype.equivFin (c.Packet 4048 2060302) none) = (true,fun _ => false) ∧
        ∀ x : Fin 4048 → X,
          (E (Fintype.equivFin (c.Packet 4048 2060302) (c.send 2060302 x))).1 = true ↔
          2060302 < ∑ i, ScalePrice.widths.ask (c.kind (x i)) := by
  obtain ⟨X,D,b,d,G,c,s,_,co,_,q,r,_,_,_,_,m,h⟩ := scale_price_trials
  exact ⟨X,D,b,d,G,c,s,co,q,r,m,h,s.packet_layout 4048 2060302 1268503⟩

#print axioms scale_price_flagged
end MIPStar.GapFormal
