import Connes.GapFormal.ShiftCost

/-! Dinur/paper/costrest.tex. Directional deviations are removed
before summing the two contributions to the residual energy. -/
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


open Curve Real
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

/-- Evaluate the squared difference of lifted actions on a vector (sec:inspect). -/
lemma defect_square (X : Op ι) (Y : Op κ) (h : 0 ≤ X) (k : 0 ≤ Y) :
    ip v (((AL).op X - (BR).op Y)^2 *ᵥ v) = N₂ (defect v X Y) := by
  exact form_sq (by rw [conjTranspose_sub,
    ((AL).positive h).posSemidef.isHermitian.eq,((BR).positive k).posSemidef.isHermitian.eq]) v

/-- Sum the individual squared differences to obtain the mean point discrepancy (sec:inspect). -/
theorem defect_cost :
    (Pts).E (fun z => ∑ a, N₂ (defect v (Aₓ z a) (Bₓ z a))) =
      gapCost v (S₁) (S₂) := by
  simp only [gapCost,meanGap,m_ip,sum_mulVec,ip_sum_r]
  refine Draw.cong _ fun z => sum_congr rfl fun a _ => ?_
  exact (defect_square v _ _ (((S₁).M z).posSemidef a).nonneg
    (((S₂).M z).posSemidef a).nonneg).symm

/-- Mean squared error under the compressed opposite action (sec:inspect). -/
def priceY :=
  (Pts).E (fun z => ∑ a, sqF (YT*(Aₓ z a) - shift n (Bₓ z a)*YT))

/-- Bound the compressed error by adding the two root costs (sec:inspect). -/
theorem shift_triangle :
    priceY v M N n ≤ (√(gapCost v (S₁) (S₂)) + √(pair v 1 n.compressed))^2 := by
  rw [← extra_cost,← defect_cost]
  apply (sqrt_le_iff.mp ?_).2
  unfold priceY
  refine stack_triangle _ (fun z a => sq_nonnegative _) (fun z a => sq_nonnegative _) ?_
  intro z a
  simp only [primary]
  rw [split_shift v n (mean_star _ _ _) (mean_star _ _ _)]
  exact (Stack.vector_add _ _).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add (sqrt_le_sqrt (root_drop _ _)) le_rfl) _)

#print axioms defect_cost
#print axioms shift_triangle
end Grove
end MIPStar.GapFormal.ScalePrice
