import Connes.GapFormal.SecantWidths

/-! Dinur/paper/costscaleprice.tex, sec:scaleprice. Retain the game before capping.
Both roles use the same type of question, answer and codec in the constructed trial. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal
set_option maxHeartbeats 1000000

/-- The trial, visible codec and exact uncapped estimate in sec:scaleprice.
The slot contains the marginal laws, perfect mirrors and finite integer realization. -/
def HasTrial : Prop :=
  ∃ (X D : Type) (_ : Fintype X) (_ : Fintype D)
    (G : Game X X D D) (c : Codec widths X D),
    Nonempty X ∧ Slot G c c ∧ (G.pow 4048).qValue ≤ 4992542905/9998852543

/-- Pass the sec:scaleprice four-tail bound to the actual finite description, retaining
the rational part and the exponential tail without any final decimal rounding. -/
theorem Slot.precise {X D : Type} [Fintype X] [Fintype D]
    {G : Game X X D D} {c : Codec widths X D} (s : Slot G c c)
    (h : (G.pow 4048).qValue ≤ 4992542905/9998852543) :
    s.game.qValue ≤ 4992542905/9998852543 + 4 * Real.exp (-(87/10)) := by
  have hd : Discrete (capped G c c 4048 2060302 1268503) :=
    Discrete.mapped_game _ _ _ _ (Discrete.power G s.discrete _)
  exact (encode_values _ hd).2.trans_le (capped_bound G c c s.left s.right tails h)

/-- Package the sec:scaleprice trial as a finite table and count the four messages. -/
theorem HasTrial.pack (h : HasTrial) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 := by
  obtain ⟨X,D,_,_,G,c,_,s,u⟩ := h
  exact ⟨s.game,s.packed u⟩

#print axioms Slot.precise
#print axioms HasTrial.pack
end MIPStar.GapFormal.ScalePrice
