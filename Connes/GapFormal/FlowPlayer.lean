import Connes.GapFormal.FlowStatic

/-! costreuse.tex. Lower bounds for the price of a decoder player. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))


/-- The normalizing price is positive (sec:reuse). -/
lemma f_pos : 0 < f₀ := by norm_num [f₀,β,lam]
/-- The variance price is positive (sec:reuse). -/
lemma c_pos : 0 < c₀ := by norm_num [c₀]
/-- The coefficient of successful labels is positive (sec:reuse). -/
lemma kappa_pos : 0 < κ₀ := by norm_num [κ₀]

/-- Lower bound the price by primary variance and propagated success (sec:reuse). -/
theorem price_floor :
    (c₀/f₀) • C₁ + (θ*κ₀) • resol S m.good ≤ P₁ := by
  have e : c₀ • C₁ + G₀ • resol S m.good ≤ resol S (chargeOp m) := by
    rw [chargeOp,map_add,map_add,map_smul,map_smul,map_smul]
    refine add_le_add (le_add_of_le_of_nonneg ?_ ?_) le_rfl
    · exact smul_le_smul_of_nonneg_left (reserve_lower S (Player.primary_pos S)) c_pos.le
    · exact smul_nonneg half_price (resol_pos S (leaked_pos S))
  rw [Ramp.price_eq]
  refine le_trans (le_of_eq ?_) (smul_le_smul_of_nonneg_left e
    (div_nonneg zero_le_one f_pos.le))
  rw [smul_add,smul_smul,smul_smul,
    show 1/f₀*c₀ = c₀/f₀ by ring,
    show 1/f₀*G₀ = θ*κ₀ by norm_num [f₀,lam,β,G₀,θ,F₀,κ₀]]

/-- The decoder price covers the required variance (sec:reuse). -/
lemma covers : Covers S P₁ :=
  (smul_le_smul_of_nonneg_right spend_price (Player.primary_pos S)).trans
    ((le_add_of_nonneg_right (smul_nonneg (mul_pos θ_pos kappa_pos).le
      (resol_pos S m.good_pos))).trans (price_floor m))

/-- Obtain the static bound for the decoder from the local insertion bound (sec:reuse). -/
theorem player_static (h : Sufficient S P₁) : Ramp.Static S (chargeOp m) :=
  fixed_charge S (covers m) h

#print axioms price_floor
#print axioms player_static
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
