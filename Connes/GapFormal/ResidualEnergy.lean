import Connes.GapFormal.ShiftTriangle

/-! Dinur/paper/costgrove.tex, costrest.tex. The actual square root
of the residual state and its one-orientation energy estimate. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

open Real
local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)

/-- Square root of the marginal weighted by Grove's W (sec:grove). -/
def base := (polar YT).X

/-- The polar factor used for the residual state is positive (sec:grove). -/
lemma base_pos : 0 ≤ base v n := (polar YT).pos

/-- The polar factor squares to the residual density (sec:grove). -/
lemma base_sq : base v n * base v n = residual v n := by
  rw [base,(polar YT).gram,conjTranspose_conjTranspose]
  exact residual_gram v n

/-- Squared trace mass of the factor equals the residual pairing (sec:grove). -/
lemma base_mass : tr (base v n * base v n) = pair v 1 n.W := by
  rw [base_sq,residual_mass]

end Grove
namespace Grove
open HS Channel Wire Leakage Decoder Real Curve
variable {A F ι κ : Type} [Fintype A] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable (v : ι × κ → ℂ)

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))

local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)
local notation "Aₓ" => (primary (S₁))
local notation "Bₓ" => (primary (S₂))

/-- Bound the residual energy in one orientation (sec:grove). -/
theorem energy_bound :
    energy (S₁) (base v n) ≤ pair v V₁ n.W +
      (√(gapCost v (S₁) (S₂)) + √(pair v 1 n.compressed))^2 := by
  have a := common_energy (S₁) (polar YT)
    (fun z i => shift n (Bₓ z i)) (fun z i => shift_star n (mean_star _ z i))
  rw [conjTranspose_conjTranspose,residual_gram,residual,weighted_trace] at a
  exact a.trans (add_le_add le_rfl (shift_triangle v M N n))

#print axioms base_sq
#print axioms energy_bound
end Grove
end MIPStar.GapFormal.ScalePrice
