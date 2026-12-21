import Connes.GapFormal.BinaryCode
import Connes.GapFormal.Games
import Connes.Dinur.TicketGame

/- Adapted from the draft Dinur/BridgeJoin/Start.lean. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

section

/-! schedules.tex, sec:schedules. The first step of §7 for a comparison game with at most 128
questions per player. Exact real arithmetic uses the common upper bound α/g for all three squared
costs. -/

open BridgeFiber
open scoped Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 4000000

namespace Start
/-- A fixed number of binary field coordinates (sec:schedules). -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2
/-- An affine seed for the first inspection from 588 bits to seven bits (sec:schedules). -/
abbrev Position := Seed (ZMod 2) (Bits 588) (Bits 7)
/-- A full answer table indexed by both seeds (sec:schedules). -/
abbrev Answers (A : Type) := Position → Position → A

set_option exponentiation.threshold 8400

/-- Widths for the first row with 294 exposed bits and seven-bit prefixes (sec:schedules). -/
abbrev dims (X : Type) : Widths X :=
  ⟨1,588,294,7,fun _ => 7,one_dvd _,one_dvd _,one_dvd _,fun _ => one_dvd _,
    by decide, by decide,fun _ => le_rfl⟩

/-- The pair of initial seeds has exactly 2^8246 choices (sec:schedules). -/
theorem count : Fintype.card (Position × Position) = 2^8246 := by
  exact (dims Unit).positions (ZMod 2) (dims Unit) (ZMod 2)
    (by simp [ZMod.card]) (by simp [ZMod.card])

/-- Count answer tables by assigning one old answer to each seed pair (sec:schedules). -/
theorem answer_count (A : Type) [Fintype A] [DecidableEq Position] :
    Fintype.card (Answers A) = (Fintype.card A)^(2^8246 : ℕ) := by
  change Fintype.card (Position → Position → A) = _
  rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul, ← Fintype.card_prod, count]

variable {X Y A B C : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- Encode a nonempty alphabet of size at most 128 into the initial prefixes (sec:schedules). -/
theorem exists_encoding (hx : Fintype.card X ≤ 128) : Nonempty (Encoding (dims X) (ZMod 2)) := by
  have h : Fintype.card ((dims X).Word (ZMod 2)) = 128 := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    change 2 ^ (7/1 : ℕ) = (128 : ℕ)
    decide
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hx.trans h.ge)
  refine ⟨⟨by simp [ZMod.card],(show 7 ≤ 294 by decide),
    fun x => e x, Function.invFun (fun x => e x), ?_⟩⟩
  intro x w hw
  have hwe : w = e x := by
    funext j
    exact congrFun hw j
  exact hwe.symm ▸ Function.leftInverse_invFun e.injective x

/-- Incidence rate for the seven-bit prefix in 294 exposed bits (sec:schedules). -/
def a : ℝ := (2^7-1)/(2^294-1)
/-- Joint rank survival bound for the equal initial widths (sec:schedules). -/
def g : ℝ := (1-a*(2^294-1)/2^294)^2
/-- Common upper bound for the squared comparison cost (sec:schedules). -/
def major : ℝ := 9 * (a / g)

/-- The common squared cost bound is nonnegative (sec:schedules). -/
theorem nn : 0 ≤ major := by norm_num [major,a,g]

/-- Bound the square of the three-term cost by nine times the largest squared term
(sec:schedules). -/
theorem charge_bound : cost a a (a/g) ^ 2 ≤ major := by
  have ha : 0 ≤ a := by norm_num [a]
  have hb : a ≤ a/g := by norm_num [a,g]
  have h := Real.sqrt_le_sqrt hb
  have k : cost a a (a / g) ≤ 3 * Real.sqrt (a / g) := by unfold cost; linarith only [h]
  have t := pow_le_pow_left₀ (by unfold cost; positivity) k 2
  rw [mul_pow, Real.sq_sqrt (ha.trans hb)] at t
  exact t.trans_eq (by unfold major; ring)

omit [Nonempty X] [Nonempty Y] in
/-- The concrete codes meet the common squared cost bound uniformly in the cell (sec:schedules). -/
theorem price_bound [Fintype A] [Fintype B] (G : Game X Y A B)
    (p : Encoding (dims X) (ZMod 2)) (q : Encoding (dims Y) (ZMod 2)) :
    price G p.code.coeff q.code.coeff (p.code.charge q.code) ≤ major := by
  rw [p.coeff, q.coeff, p.charge]
  have hd (x : X) (y : Y) : WidthsCharge (dims X) (dims Y) x y = a/g := by
    unfold WidthsCharge WidthsInc WidthsRank
    simp only [max_self]
    norm_num [a,g]
  simp only [price,hd]
  change (∑ x, ∑ y, G.μ x y * cost a a (a/g)^2) ≤ major
  simp_rw [← Finset.sum_mul]
  exact (mul_le_of_le_one_left (sq_nonneg _) G.sum_μ_le_one).trans charge_bound

/-- Evaluate the first rational bound using the Ticket gap (sec:schedules). -/
theorem arithmetic {c : ℝ} (hc : 0 ≤ c) (hb : c ≤ major) :
    c / ((1/2:ℝ)^276 + c) < 4342/1000000 := by
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < (1/2)^276 + c)).mpr
  have ht : major < (4342/1000000:ℝ) * ((1/2)^276 + major) := by norm_num [major,a,g]
  linarith only [hb,ht]

variable [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The inspected first power has finite value below 0.004342 (sec:schedules). -/
theorem first (G : Game X Y A B) (ht : G.total ≠ 0) (hval : G.qValue ≤ 1 - (1/2:ℝ)^276)
    (p : Encoding (dims X) (ZMod 2)) (q : Encoding (dims Y) (ZMod 2))
    (T : Trial X Y A B C)
    (hc : ∀ x y a b, G.V x y a b = true ↔ T.left x y a = T.right x y b) :
    (powered p.code q.code T).qValue < 4342/1000000 := by
  have h := subspace_power p.code q.code T G ht (by positivity) hval hc
  exact h.trans_lt (arithmetic (price_nn _ _ _ _) (price_bound G p q))

end Start

end

/- Adapted from the draft Dinur/BridgeJoin/TicketPower.lean. -/
section

/-! ticketpremise.tex and schedules.tex, sec:schedules. Apply the finite soundness theorem to the
privately verified Ticket input. The old measurements need not be projective. -/

open BridgeFiber
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

namespace Start
open Ticket

/-- Instantiate the initial power on Ticket with the verified comparison and no extra test
(sec:schedules). -/
theorem ticket_stage :
    ∃ (p : Encoding (dims (Fin 121)) (ZMod 2)) (q : Encoding (dims (Fin 101)) (ZMod 2))
      (T : Trial (Fin 121) (Fin 101) (Fin 4) (Fin 4) (Fin 2 × Bool)),
      (∀ x y a b, spec.game.toGame.V x y a b = true ↔ T.left x y a = T.right x y b) ∧
      (∀ x y a b, T.extra x y a b = true) ∧
      (powered p.code q.code T).qValue < 4342/1000000 := by
  obtain ⟨p⟩ := exists_encoding (X := Fin 121) (by simp)
  obtain ⟨q⟩ := exists_encoding (X := Fin 101) (by simp)
  have h :
      ∀ (x : Fin 121) (y : Fin 101), ∃ f g : Fin 4 → Fin 2 × Bool, ∀ a b,
        spec.game.toGame.V x y a b = true ↔ f a = g b := ticket_summary.2.2
  choose f g hfg using h
  let T : Trial (Fin 121) (Fin 101) (Fin 4) (Fin 4) (Fin 2 × Bool) :=
    ⟨f, g, fun _ _ _ _ => true⟩
  have ht := MIPStar.Connes.Amplify.nonzero_of_perfect (A:=Fin 4) (B:=Fin 4)
    spec.game.toGame co_one
  exact ⟨p,q,T,hfg,fun _ _ _ _ => rfl,
    first (X:=Fin 121) (Y:=Fin 101) (A:=Fin 4) (B:=Fin 4) spec.game.toGame ht q_bound p q T hfg⟩

end Start

end

end MIPStar.GapFormal.Affine
