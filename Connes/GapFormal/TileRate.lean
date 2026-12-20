import Connes.GapFormal.TileSign

/-! costpacked.tex. Integrating the hidden disagreement for a visible word. -/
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
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

/-- Squared sign discrepancy of a pair of masked readings (sec:packed). -/
def term (T : Label → V →ₗ[F] V) (f : Label → A → V) (g : Label → B → V)
    (M : Label → Projectors A ι) (N : Projectors B κ) (z : Tape F V) :=
  Board.term v (BridgePath.joint (M (t D z)) N
      (fun a => P.twist.bit (f (t D z) a) (T (t D z) (s D z)))
      (fun b => P.twist.bit (g (t D z) b) (T (t D z) (s D z))))

/-- Average the conditional estimate under the actual tape law (sec:packed). -/
lemma rate (T : Label → V →ₗ[F] V) (f : Label → A → V) (g : Label → B → V)
    (M : Label → Projectors A ι) (N : Projectors B κ) :
    law.E (fun z => term D P v T f g M N z ^ 2) ≤
    4*price*(U Index).E (fun j => (U Diag).E fun i =>
      event v (M (D.label j i)) N (disagree (f (D.label j i)) (g (D.label j i)))) := by
  rw [integrate,← Draw.scale]
  refine Draw.mono _ fun j => ?_
  rw [← Draw.scale]
  refine Draw.mono _ fun i => ?_
  have h := fixed D P v j i (T (D.label j i)) (f (D.label j i))
    (g (D.label j i)) (M (D.label j i)) N
  rw [blind,Draw.product_E] at h
  exact h

/-- Squared price for an ordinary fixed measurement (sec:packed). -/
def p₁ := 4*price
/-- Squared price with the bottom row density allowance (sec:packed). -/
def p₃ := 4*price*factor

/-- Bound root mean sign error using an ordinary cell discrepancy (sec:packed). -/
lemma ordinary (T : Label → V →ₗ[F] V) (f : A → V) (g : B → V)
    (M : Projectors A ι) (N : Projectors B κ) :
    rms law.w (term D P v T (fun _ => f) (fun _ => g) (fun _ => M) N) ≤
      Real.sqrt p₁ * Real.sqrt (event v M N (disagree f g)) := by
  rw [← Real.sqrt_mul (by norm_num [p₁,price] : 0 ≤ p₁)]
  apply Real.sqrt_le_sqrt
  simpa only [Draw.const] using rate D P v T (fun _ => f) (fun _ => g) (fun _ => M) N

/-- Pay for bottom row sign error under a uniform visible label (sec:packed). -/
lemma bottom (f : A → V) (g : Label → B → V) (M : Label → Projectors A ι)
    (N : Projectors B κ) :
    rms law.w (term D P v (fun _ => LinearMap.id) (fun _ => f) g M N) ≤
    Real.sqrt p₃ * Real.sqrt ((U Label).E
      (fun i => event v (M i) N (disagree f (g i)))) := by
  rw [← Real.sqrt_mul (by norm_num [p₃,price,factor] : 0 ≤ p₃)]
  apply Real.sqrt_le_sqrt
  refine (rate D P v (fun _ => LinearMap.id) (fun _ => f) g M N).trans ?_
  rw [p₃,mul_assoc (4*price)]
  exact mul_le_mul_of_nonneg_left (density _ (fun i => event_nn v (M i) N
    (disagree f (g i))) D.chart) (by norm_num [price])

#print axioms ordinary
#print axioms bottom
end MIPStar.GapFormal.ScalePrice.Tile
