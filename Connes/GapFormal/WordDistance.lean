import Mathlib.Algebra.QuadraticDiscriminant
import Connes.GapFormal.WordCross

/-! Dinur/paper/costenergy.tex eq:wordtransfer. Cauchy on the two
words after inserting both success and residual effects. -/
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

variable (U V : ι × κ → ℂ) (T : Scan F ι) (H : Scan F κ)
local notation "aP" => (primary T)
local notation "bP" => (primary H)

open Real
variable (j : ℕ) (X : Op ι) (Y : Op κ)

/-- Cross term of the two weighted words (eq:wordtransfer). -/
def crossTerm := ip v (((BR).op Y * K T H^j * (AL).op X) *ᵥ v)

/-- Squared distance of the two weighted words (eq:wordtransfer). -/
def distance := pair v (repeatL T j X) Y + pair v X (repeatL H j Y) -
    2*crossTerm v T H j X Y

variable {X Y}

/-- Scale the cross term to obtain a family of quadratic bounds (eq:wordtransfer). -/
lemma cross_aux (p : 0 ≤ X) (q : 0 ≤ Y) (t : ℝ) :
    2*(t*crossTerm v T H j X Y) ≤
    t^2*pair v (repeatL T j X) Y + pair v X (repeatL H j Y) := by
  have g := word_cross (t • ((BR).op (root q) *ᵥ v)) v T H j X (root q) p
  rw [ip_smul_l,ip_adj,((BR).positive (root_pos q)).posSemidef.isHermitian.eq,
    mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,root_sq,
    pair_scale,right_factor,root_star,root_sq] at g
  exact g

/-- The weighted word distance is nonnegative (eq:wordtransfer). -/
theorem distance_nn (p : 0 ≤ X) (q : 0 ≤ Y) : 0 ≤ distance v T H j X Y := by
  rw [distance,sub_nonneg]
  simpa only [one_pow,one_mul] using cross_aux v T H j p q 1

/-- Bound the cross term by the geometric mean of the two costs (eq:wordtransfer). -/
theorem cross_bound (p : 0 ≤ X) (q : 0 ≤ Y) :
    crossTerm v T H j X Y ≤ √(pair v (repeatL T j X) Y) * √(pair v X (repeatL H j Y)) := by
  rw [← sqrt_mul (pair_nn v (rep_pos _ _ _ p) q)]
  apply le_sqrt_of_sq_le
  have a : discrim (pair v (repeatL T j X) Y) (-2*crossTerm v T H j X Y)
      (pair v X (repeatL H j Y)) ≤ 0 := by
    exact discrim_le_zero fun t => by linarith only [cross_aux v T H j p q t]
  unfold discrim at a
  linarith only [a]

#print axioms distance_nn
#print axioms cross_bound
end Grove
end MIPStar.GapFormal.ScalePrice
