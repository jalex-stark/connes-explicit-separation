import Connes.GapFormal.WidthLaw
import Mathlib.Tactic.FinCases

/-! Dinur/paper/costterminal.tex and Signal/LUMEN.md. Keep the two types
separate even where the widths coincide. False denotes type X and true type Y. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur.Packing
set_option maxHeartbeats 1500000

/-- Line, batch, full, or a prefix with zero-based stage index (sec:terminal). -/
abbrev Role := Fin 3 ⊕ Fin 19
/-- Pair the endpoint type with its prompt role (sec:terminal). -/
abbrev Kind := Bool × Role

/-- The five measured weights for an endpoint (sec:terminal). -/
structure Measured where
  P : ℕ
  J : ℕ
  I : ℕ
  A : ℕ
  C : ℕ

/-- Total measured weight at one endpoint (sec:terminal). -/
def Measured.total (v : Measured) := v.P + v.J + v.I + v.A + v.C

/-- All integer sampling parameters and widths needed at the two endpoints. The common scale for
the measured and variation coefficients is 10^8. The mixing coefficient is expressed in
thousandths (sec:terminal). -/
structure Tariff where
  measured : Bool → Measured
  cross : ℕ
  mix : ℕ
  line : ℕ
  batch : ℕ
  full : ℕ
  addr : Bool → ℕ
  slots : ℕ

/-- Beam's exact weights, with 13 slots in the batch (sec:terminal). -/
def beamRates : Tariff where
  measured
    | false => ⟨33952735930,16884568355,2220498998,595836884,5066538287⟩
    | true => ⟨33953942093,16884568745,2220499051,595550008,5067366539⟩
  cross := 1063376072
  mix := 929
  line := 735849721
  batch := 23696396
  full := 547556837
  addr x := if x then 98 else 100
  slots := 13

/-- Lumen's exact weights, with 14 slots in the batch (sec:terminal). -/
def lumenRates : Tariff where
  measured
    | false => ⟨33155701052,21884965590,3817868827,612943909,5089855444⟩
    | true => ⟨33250224958,21885002064,3817875245,590019679,5158003146⟩
  cross := 1076461146
  mix := 931
  line := 730657380
  batch := 29453825
  full := 547498345
  addr x := if x then 100 else 280
  slots := 14

namespace Tariff
variable (t : Tariff)

/-- Total weight of the two measured endpoints and the cross test (sec:terminal). -/
def total := (t.measured false).total + (t.measured true).total + t.cross
/-- Normalization for independent prompts over both endpoints (sec:terminal). -/
def variation := 2 * (t.line + t.batch + t.full)
/-- Convert the mixing weight from thousandths to a probability (sec:terminal). -/
def rho : ℝ := t.mix / 1000

/-- Each symmetric test contributes both endpoints. The other tests use fair orientation and the
prefix stages are uniform (sec:terminal). -/
def mu (i : Kind) : ℝ :=
  let v := t.measured i.1
  (match i.2 with
    | .inl k => ![2*(v.P:ℝ) + v.J + v.A, 2*(v.I:ℝ) + v.J, (v.A:ℝ) + v.C + t.cross] k
    | .inr _ => (v.C:ℝ) / 19) / (2*t.total)

/-- Independent prompt law supported on line, batch and full prompts (sec:terminal). -/
def nu (i : Kind) : ℝ :=
  (match i.2 with
    | .inl k => ![(t.line:ℝ), t.batch, t.full] k
    | .inr _ => 0) / t.variation

/-- Physical format law after mixing measured and independent draws (sec:terminal). -/
def marginal (i : Kind) := t.rho * t.mu i + (1-t.rho) * t.nu i

/-- Three flags, the address fields, and the visible random data. Prefix flags include the
five-bit stage (sec:terminal). -/
def questions (i : Kind) : ℕ :=
  let both := 3 + t.addr false + t.addr true + 180
  match i.2 with
  | .inl k => ![3+t.addr i.1+18*19,3+t.addr i.1+18*(2*19+3),both+18*(19+66)] k
  | .inr j => both + 5 + 18*j.val

/-- Reply length for each endpoint and role (sec:terminal). -/
def answers (i : Kind) : ℕ :=
  match i.2 with
  | .inl k => ![14*18,t.slots*8,20*18+19*16] k
  | .inr _ => 66*18

/-- Collect the format law and both length functions (sec:terminal). -/
def widths : WidthLaw Kind := ⟨t.marginal,t.questions,t.answers⟩

/-- Exact normalizing constants for both mixtures (sec:terminal). -/
theorem totals :
    beamRates.total = 118505480962 ∧ beamRates.variation = 2614205908 ∧
    lumenRates.total = 130338921060 ∧ lumenRates.variation = 2615219100 := by
  decide +kernel

end Tariff
#print axioms Tariff.totals
end MIPStar.GapFormal.Signal
