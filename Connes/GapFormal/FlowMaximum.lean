import Connes.GapFormal.FlowPay

/-! costreuse.tex. Nonpositivity of the maximum, including zero-dimensional
input. An arbitrarily small positive linear perturbation forces stopping. -/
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

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {P T Y : Op ι} (a : 0 ≤ T)
local notation "First" => (fc a first)
local notation "Second" => (fc a second)


/-- The compact maximum argument forces the potential to be nonpositive (sec:reuse). -/
theorem nonpositive (h : Covers S P) (j : Sufficient S P) (d : T ∈ domain ι) :
    potential S P T ≤ 0 := by
  by_contra! r
  obtain ⟨η,p,u,_⟩ := small_two (mul_pos (sub_pos.mpr decay_lt) r)
    (by norm_num : (0:ℝ)<1) (radius ι) 0
  obtain ⟨X,x,m⟩ := exists_max S P η
  have k : Stopped S X := stop (covers_pos S h) j x p m
  have c := transfer S x.1 h k
  have l := in_domain (fc_second x.1) (second_box x.1)
  have f : potential S P T ≤ objective S P η X :=
    (le_add_of_nonneg_right (mul_nonneg p.le (positive d.1))).trans (m d)
  have g : potential S P (fc x.1 second) ≤ objective S P η X :=
    (le_add_of_nonneg_right (mul_nonneg p.le (positive l.1))).trans (m l)
  have w := mul_le_mul_of_nonneg_left g decay_pos.le
  have z := mul_le_mul_of_nonneg_left f (sub_pos.mpr decay_lt).le
  have q := mul_le_mul_of_nonneg_left (domain_bound x) p.le
  unfold objective at w z
  linarith only [u,c,w,z,q]

include a in
/-- Deduce the gain bound for every positive penalty below the scalar cap (sec:reuse). -/
theorem base_bound (h : Covers S P) (j : Sufficient S P) (d : T ≤ β • (1:Op ι)) :
    θ*spectral cash T ≤ cost P T/2 + θ*ce*energy S T := by
  linarith only [cash_paid S a P,nonpositive S h j (in_domain a d)]

#print axioms nonpositive
#print axioms base_bound
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
