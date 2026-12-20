import Connes.GapFormal.Fluctuation
import Connes.GapFormal.PrincipalPrice

/-! Dinur/paper/costbatch.tex. Combine the principal and fluctuation
inputs, with both negative coefficients kept after the positive inverse. -/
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

variable (j : ℕ)
local notation "Dⱼ" => (distance v (S₁) (S₂) j)
local notation "p₂" => (e.rawP M N v)

open Bill

omit [DecidableEq F] in
/-- Geometric averaging commutes with a single mean channel step (sec:ramp). -/
lemma commute_geo (S : Scan F ι) (X : Op ι) :
    geo S (L S X) = L S (geo S X) := by
  apply step_inj S
  rw [step_geo,step_eq]
  have e := congrArg (L S) (step_geo S X)
  rwa [step_eq,L_sub,L_scale,L_scale,eq_comm] at e

/-- Express the principal term via the two geometric observables (sec:ramp). -/
lemma expand_remainder :
    pair v (L (S₁) (geo (S₁) (remainderOp m))) n.W =
    a₁*pair v (repeatL (S₁) 1 (geo (S₁) V₁)) n.W +
    b₁*pair v (repeatL (S₁) 2 (geo (S₁) V₁)) n.W +
    G₀*pair v (repeatL (S₁) 1 (geo (S₁) m.good)) n.W := by
  simp only [remainderOp,map_add,map_smul,L_add,L_scale,commute_geo,pair_add_left,
    pair_smul_l]
  rfl

/-- Price the fluctuation of one residual input by its directional variance (sec:ramp). -/
theorem one_remainder :
    post v M N n (remainderOp m) ≤
      a₁*pair v (repeatL (S₁) 1 (geo (S₁) V₁)) n.W +
      b₁*pair v (repeatL (S₁) 2 (geo (S₁) V₁)) n.W +
      G₀*pair v (repeatL (S₁) 1 (geo (S₁) m.good)) n.W + q₁*pair v V₁ n.W := by
  have a := fluctuate m (residual_pos v n)
  rw [residual,weighted_trace,weighted_trace,expand_remainder] at a
  exact a

/-- Combine both orientations of the principal and fluctuation estimates (sec:ramp). -/
theorem remainder_price :
    (post v M N n (remainderOp m) + post (reverse v) N M m (remainderOp n))/2 ≤
    Bill.cost p₂ (vW v M N m n) (err₂ v m n) := by
  have a := one_remainder v M N m n
  have b := one_remainder (reverse v) N M n m
  simp only [flip_pair] at b
  have c := principal_price v M N m n
  unfold futureC futureS future track vW at c
  unfold vW
  linarith only [a,b,c]

#print axioms remainder_price
end Grove
end MIPStar.GapFormal.ScalePrice
