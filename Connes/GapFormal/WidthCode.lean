import Connes.Dinur.BridgeJoin.Code
import Connes.Dinur.BridgeFiber.Positions

/- Adapted from the draft Dinur/BridgeJoin/Widths.lean. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! inspection.tex, sec:inspect and balanced.tex, eq:charges. Exact §2–3 constants for prefix
codes over arbitrary binary extension fields. The width hypotheses are arithmetic on
cardinalities. -/

open BridgeFiber
set_option maxHeartbeats 2000000
variable {X X' : Type} (D : Widths X) (E : Widths X')

/-- All affine positions allow arbitrary binary matrices (sec:inspect). -/
scoped instance lin (V W : Type) [AddCommGroup V] [AddCommGroup W] [Module (ZMod 2) V]
    [Module (ZMod 2) W] [Fintype V] [DecidableEq V] [Fintype W] :
    Fintype (V →ₗ[ZMod 2] W) :=
  Fintype.ofInjective (fun f : V →ₗ[ZMod 2] W => (f : V → W)) DFunLike.coe_injective

/-- Local squared change coefficient for a prefix of the given depth (sec:inspect). -/
def WidthsLocal (x : X) : ℝ := ((2 : ℝ)^(D.a x)-1)/(2^(D.b-D.h)-1)
/-- Probability that a nonzero frequency lies in the exposed prefix space (sec:inspect). -/
def WidthsInc (x : X) : ℝ := ((2 : ℝ)^(D.a x)-1)/(2^D.h-1)
/-- Lower bound on the probability that the prefix map has full rank (sec:inspect). -/
def WidthsRank : ℝ := 1-((2 : ℝ)^D.r-1)/2^(D.b-D.h)
/-- Larger incidence rate divided by both rank survival factors (sec:inspect). -/
def WidthsCharge (x : X) (y : X') : ℝ :=
  max (WidthsInc D x) (WidthsInc E y) / (WidthsRank D * WidthsRank E)

/-- The prefix words and the decoder specify the game. The disjointness condition follows from
the stated decoding equation (sec:inspect). -/
structure Encoding (D : Widths X) (K : Type) [Field K] [Fintype K] where
  size : Fintype.card K = 2^D.q
  cap : D.r ≤ D.h
  word : ∀ x, D.Head K x
  dec : D.Word K → X
  hit : ∀ x w, leading K (show D.a x/D.q ≤ D.r/D.q from
    Nat.div_le_div_right (D.depth x)) w = word x → dec w = x

namespace Encoding
variable {D : Widths X} {E : Widths X'} {K K' : Type}
  [Field K] [Fintype K] [DecidableEq K] [Field K'] [Fintype K'] [DecidableEq K']
  (p : Encoding D K) (q : Encoding E K')

/-- Use leading coordinates and the chosen prefix decoder for the affine code (sec:inspect). -/
def code : Code X K (D.Index K) (D.Exposed K) (D.Word K) (D.Head K) where
  C x := leading K (Nat.div_le_div_right (D.depth x))
  onto _ := leading_onto K _
  b := p.word
  dec := p.dec
  hit := p.hit
  n := 2 ^ (D.b - D.h)
  large := one_lt_pow₀ (by decide) (Nat.sub_ne_zero_of_lt D.gap)
  enough := by
    rw [show Fintype.card (D.Word K) = 2^D.r from card_coordinates K p.size D.qr]
    exact Nat.pow_le_pow_right (by decide) D.fits
  lower H i := fiber_lower_bits H i
    (card_coordinates K p.size D.qb) (card_coordinates K p.size D.qh) D.gap.le
  fits x := by
    rw [show Fintype.card (D.Head K x) = 2^D.a x from card_coordinates K p.size (D.qa x)]
    rw [show Fintype.card (D.Exposed K) = 2^D.h from card_coordinates K p.size D.qh]
    exact Nat.pow_le_pow_right (by decide) ((D.depth x).trans p.cap)

/-- The concrete local coefficient equals the width formula (sec:inspect). -/
theorem coeff : p.code.coeff = WidthsLocal D := by
  funext x
  have h : Fintype.card (D.Head K x) = 2^D.a x := card_coordinates K p.size (D.qa x)
  simp [Code.coeff, code, WidthsLocal,h]

/-- The code's rank bound uses exactly the prescribed dimensions (sec:inspect). -/
theorem rank : p.code.g = WidthsRank D := by
  have h : Fintype.card (D.Word K) = 2^D.r := card_coordinates K p.size D.qr
  simp [Code.g, code, WidthsRank,h]

omit [DecidableEq K] in
include p in
/-- Convert the Fourier incidence rate into a ratio of binary cardinalities (sec:inspect). -/
theorem incidence (x : X) :
    BridgeFourier.rate (D.Exposed K) (D.Head K x) = WidthsInc D x := by
  have h : Fintype.card (D.Head K x) = 2^D.a x := card_coordinates K p.size (D.qa x)
  have c : Fintype.card (D.Exposed K) = 2^D.h := card_coordinates K p.size D.qh
  simp [BridgeFourier.rate, WidthsInc, h,c]

/-- Recover the joint width charge for the two concrete codes (sec:inspect). -/
theorem charge : p.code.charge q.code = WidthsCharge D E := by
  funext x y
  rw [Code.charge, p.incidence, q.incidence, p.rank, q.rank]
  rfl

end Encoding

#print axioms Encoding.code
#print axioms Encoding.coeff
#print axioms Encoding.charge
end MIPStar.GapFormal.Affine
