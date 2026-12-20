import Connes.GapFormal.RampHardMoments
import Connes.GapFormal.Questions
import Connes.GapFormal.Combined
import Connes.GapFormal.TerminalLaws
import Connes.GapFormal.BeamCharges
import Connes.GapFormal.LumenCharges
import Connes.GapFormal.BinaryMessages
import Connes.GapFormal.PacketLayout
import Connes.GapFormal.ProductSharp
import Connes.GapFormal.TicketBlock

/-! Statement checks for lem:correlated, thm:main and sec:scaleprice.
Compile both existential constructions and both forms of repetition in the same environment. -/
namespace MIPStar.GapFormal

-- paper/correl.tex, lem:correlated
example {X Y A B : Type} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) {ρ δ : ℝ} {h : ℕ}
    (cmp : Comparison G) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hd : 0 ≤ δ)
    (hq : G.qValue ≤ 1 - δ) (hc : G.coValue = 1) (hh : 0 < h) :
    (G.pow (2*h)).coValue = 1 ∧
    (G.pow (2*h)).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/(3*(1+2/(1-ρ))))) :=
  correlated_power G cmp mc hr hr' hd hq hc hh

-- paper/subspace.tex, thm:main
example : ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧
    (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧ C.qValue ≤ 495/1000 :=
  questions31

-- paper/costscaleprice.tex, sec:scaleprice
example (C : CGame) : messageBits C =
    Nat.clog 2 C.nX + Nat.clog 2 C.nY + Nat.clog 2 C.nA + Nat.clog 2 C.nB := rfl

example (C : CGame) : messageBytes C =
    (Nat.clog 2 C.nX + 7)/8 + (Nat.clog 2 C.nY + 7)/8 +
    (Nat.clog 2 C.nA + 7)/8 + (Nat.clog 2 C.nB + 7)/8 := rfl

example : ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
    C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧
    C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧ messageBits C ≤ 6657612 :=
  scale_price

example : ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
    C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
    messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  scale_price_bytes

example :
    ∃ (X D : Type) (_ : Fintype X) (_ : Fintype D)
      (G : Game X X D D) (c : Signal.Codec ScalePrice.widths X D)
      (s : ScalePrice.Slot G c c),
      let C := s.packet 4048 2060302 1268503
      (G.pow 4048).qValue ≤ 4992542905/9998852543 ∧ C.coValue = 1 ∧
      C.qValue ≤ 4992542905/9998852543 + 4 * Real.exp (-(87/10)) ∧
      C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  scale_price_trials

example (C : CGame) (budget : ℕ) :
    messageBits C ≤ budget ↔
      ∃ x y a b : ℕ, x+y+a+b ≤ budget ∧
        Nonempty (Fin C.nX ↪ (Fin x → Bool)) ∧ Nonempty (Fin C.nY ↪ (Fin y → Bool)) ∧
        Nonempty (Fin C.nA ↪ (Fin a → Bool)) ∧ Nonempty (Fin C.nB ↪ (Fin b → Bool)) :=
  messageBits_le_iff C budget

-- PRODUCT_CODE.md §4
example :
    (powerTable Connes.Dinur.Ticket.spec.game (2^281)).coValue = 1 ∧
    (powerTable Connes.Dinur.Ticket.spec.game (2^281)).qValue ≤ 1/80 :=
  ticket_product_start

example {X Y A B : Fin 15000 → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i))
    (cmp : ∀ i, Comparison (G i))
    (hq : ∀ i, (G i).qValue ≤ 1 - (79/80)/1024)
    (hc : ∀ i, (G i).coValue = 1) :
    (Independent.game (fun i => Law.threeFifths (G i))).coValue = 1 ∧
    (Independent.game (fun i => Law.threeFifths (G i))).qValue ≤
      Real.exp (-(704/1000)) ∧
    (Independent.game (fun i => Law.threeFifths (G i))).qValue < 1/2 :=
  product_code_sharp G cmp hq hc

#print axioms correlated_power
#print axioms questions31
#print axioms scale_price
#print axioms scale_price_bytes
#print axioms scale_price_trials
#print axioms scale_price_flagged
#print axioms messageBits_le_iff
#print axioms messageBytes_le_iff
#print axioms correlated_product
#print axioms product_code
#print axioms ticket_product_start
#print axioms product_code_sharp
end MIPStar.GapFormal
