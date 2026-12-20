import Connes.GapFormal.HarmonicFinish

/-! costblock.tex eq:blockprice as used in costweighted.tex and costrest.tex. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

variable (P R : Projectors F ι)

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

open Real Curve
variable (c : Chart F)
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable [DecidableEq F] (e₀ : Geometry F) (N : Instruments F ι)
local notation "S₁" => (scan e₀ N)


/-- Whole and separate blocks funded together for every positive insertion (eq:blockprice). -/
theorem price [CharP F 2] (l : e₀.lines = through c) (r : Prompt.Rare c e₀)
    (q : Fintype.card F = 2^18) : BlockPrice S₁ := by
  intro B p
  obtain ⟨V,k⟩ := exists_book p S₁
  obtain ⟨i,j⟩ := separate V p S₁ k
  obtain ⟨u,w⟩ := mean_prices V p S₁ k
  have m := Ramp.var_pos S₁ p
  have en := Ramp.en_pos S₁ p
  have t := aggregate m (Grid.nonneg _ (intra_nn V p S₁)) (Grid.nonneg _ (self_nn' V p S₁))
    (Grid.nonneg _ (variety_nn V p S₁)) en i j (joint V p S₁ k) (move_cap V p S₁)
    (motion V p c e₀ N l r k q) (cost_bound V p S₁)
  simpa only [pow_two] using settle m en (drift_nn S₁ B p) t u w

#print axioms price
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
