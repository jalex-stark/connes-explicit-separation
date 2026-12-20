import Connes.GapFormal.Reservations

/-! Dinur/paper/costdirect.tex eq:directS for the exposed vectors of
the actual inspected game. E₂ already averages both physical placements. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Menu
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.Transfer Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder Kronecker
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {X D ι κ J : Type} [Fintype X] [Nonempty X] [Fintype D]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {m : Menu X} {V : X → X → D → D → Bool} {s : X → Style} {q : ℝ}
  {price : J → Penalty} {hq : 0 ≤ q} (S : Exposure (m.game V q hq) price ι κ)
open Connes.Dinur.BridgeJoin Moving
variable (t : Tariff)

/-- The exposed charge at a pair of prompts is nonnegative (eq:directS). -/
lemma d_nn (x y : X) : 0 ≤ S.D x y :=
  (add_nonneg (sq_nonnegative _) (sq_nonnegative _)).trans (S.cost x y).full

/-- The squared role cost for a test that may be inspected (eq:directS). -/
def tested (p : Draw (X × X)) :=
  t.k*E₂ (fair p) (Signal.loss S)+E₂ (fair p) S.D

/-- The combined test loss and charge is nonnegative (eq:directS). -/
lemma tested_nn (p : Draw (X × X)) : 0 ≤ tested S t p :=
  add_nonneg (mul_nonneg t.pos.1.le ((fair p).nn fun _ => event_nn _ _ _ _))
    ((fair p).nn fun _ => d_nn S _ _)

/-- Pilot loss is ignored. All other losses refer to the actual comparison (eq:directS). -/
def ledger : Ledger :=
  ⟨tested S t m.P,tested S t m.J,E₂ (fair m.I) S.D,
    tested S t m.A,tested S t m.C,tested S t m.B,
    tested_nn S t _,tested_nn S t _,(fair _).nn (fun _ => d_nn S _ _),
    tested_nn S t _,tested_nn S t _,tested_nn S t _⟩

/-- Separate the raw weighted cost into measured and independent payments (eq:directS). -/
theorem ledger_eq (η : ℝ) :
    η*(ledger S t).measured q + η*W.ind*E₂ m.independent S.D =
      η*t.k*(q*m.activeLoss (Signal.loss S)) +
      η*m.integrate q (fun z => S.D z.1 z.2) := by
  rw [m.expand,m.activeLoss_eq]
  simp only [Ledger.measured,ledger,tested,E₂]
  ring

variable {t} {r : Reserve} {η : ℝ}

/-- Use the independent payment to cover common-center variation (eq:directS). -/
theorem with_independent (h : r.Valid t q η) (hc : separationPrice ∈ Set.range price) :
    η*(ledger S t).measured q + (r.b+W.γ)*spread S ≤
      η*t.k*(q*m.activeLoss (Signal.loss S)) +
      η*m.integrate q (fun z => S.D z.1 z.2) := by
  rw [← ledger_eq]
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (separation S hc)
    (add_pos h.center W.shares.2.1).le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h.ind (m.independent.nn fun _ => d_nn S _ _))) _

#print axioms ledger_eq
#print axioms with_independent
end MIPStar.GapFormal.ScalePrice.Menu
