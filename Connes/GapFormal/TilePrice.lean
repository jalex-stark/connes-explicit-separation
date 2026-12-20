import Connes.GapFormal.TilePath

/-! costpacked.tex. Rational upper prices with room inside the loss divisor. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

variable (D : Design F V) (P : Pairing F V)
variable (L : A → V × V) (R : B → V × V)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

open Real

/-- Bound the square root of the first price by the retained mass term (sec:packed). -/
private lemma first_price : sqrt p₁ ≤ sqrt retained * (2935/1000) := by
  apply (sqrt_le_left (by positivity : 0 ≤ sqrt retained * (2935/1000))).mpr
  rw [mul_pow,sq_sqrt (by norm_num [retained] : 0 ≤ retained)]
  norm_num [retained,p₁,price]

/-- Bound the square root of the third price by the retained mass term (sec:packed). -/
private lemma third_price : sqrt p₃ ≤ sqrt retained * (2950/1000) := by
  apply (sqrt_le_left (by positivity : 0 ≤ sqrt retained * (2950/1000))).mpr
  rw [mul_pow,sq_sqrt (by norm_num [retained] : 0 ≤ retained)]
  norm_num [retained,p₃,price,factor]

/-- Rational prices for the ordinary cells and the bottom row (sec:packed). -/
def budget := payment D P L R S v (2935/1000) (2950/1000)

/-- Bound the cost of independent uniform masks by the rational price (sec:packed). -/
theorem uniform :
    sqrt (S.cubeMean (grid P L R) P.twist v unif) ≤ budget D P L R S v := by
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr (by norm_num [retained] : 0 < retained))
  refine (seven D P L R S v).trans ?_
  unfold budget payment bill
  linarith only [
    mul_le_mul_of_nonneg_right first_price (sqrt_nonneg (e12 L R S v)),
    mul_le_mul_of_nonneg_right third_price (sqrt_nonneg (e32 D P L R S v)),
    mul_le_mul_of_nonneg_right third_price (sqrt_nonneg (e31 D P L R S v)),
    mul_le_mul_of_nonneg_right third_price (sqrt_nonneg (e33 D P L R S v)),
    mul_le_mul_of_nonneg_right first_price (sqrt_nonneg (e13 L R S v)),
    mul_le_mul_of_nonneg_right first_price (sqrt_nonneg (e23 L R S v)),
    mul_le_mul_of_nonneg_right first_price (sqrt_nonneg (e21 L R S v))]

#print axioms uniform
end MIPStar.GapFormal.ScalePrice.Tile
