import Connes.GapFormal.PackedTable

/-! Dinur/paper/costterminal.tex and Signal/LUMEN.md. The only analytic input
in these implications concerns a single pair of local refined effects. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Connes.Dinur
set_option maxHeartbeats 1000000

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B}

/-- The 5852-fold capped verifier, assuming the indicated one-slot inequalities (sec:terminal). -/
theorem beam_from_local {c : Codec beamRates.widths X A} {e : Codec beamRates.widths Y B}
    (h : Rules beamRates G c e)
    (cost : ∀ i, LocalCost G BeamRun.rates (BeamRun.prices i) (beamRates.tilt c.kind e.kind)) :
    let C := h.game 5852 3862701 1823702
    C.coValue = 1 ∧ C.qValue < 499961/1000000 ∧
      C.nX ≤ 2^3862702 ∧ C.nY ≤ 2^3862702 ∧ C.nA ≤ 2^1823702 ∧ C.nB ≤ 2^1823702 := by
  have hlim := h.finish Beam.tails
    (beam_power G h.nz (h.estimates Tariff.beam_prices BeamRun.checked cost)) cutoff.1
  rw [show 3862701+1 = (3862702:ℕ) by rfl] at hlim
  exact hlim

/-- The 6278-fold capped verifier under the Lumen one-slot inequalities (sec:terminal). -/
theorem lumen_from_local {c : Codec lumenRates.widths X A} {e : Codec lumenRates.widths Y B}
    (h : Rules lumenRates G c e)
    (cost : ∀ i, LocalCost G Lumen.rates (Lumen.prices i) (lumenRates.tilt c.kind e.kind)) :
    let C := h.game 6278 4843538 1890161
    C.coValue = 1 ∧ C.qValue < 499942/1000000 ∧
      C.nX ≤ 2^4843539 ∧ C.nY ≤ 2^4843539 ∧ C.nA ≤ 2^1890161 ∧ C.nB ≤ 2^1890161 := by
  have hlim := h.finish Lumen.tails
    (lumen_power G h.nz (h.estimates Tariff.lumen_prices Lumen.checked cost)) cutoff.2
  rw [show 4843538+1 = (4843539:ℕ) by rfl] at hlim
  exact hlim

#print axioms beam_from_local
#print axioms lumen_from_local
end MIPStar.GapFormal.Signal
