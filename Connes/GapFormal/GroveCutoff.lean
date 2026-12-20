import Connes.GapFormal.CutoffStack

/-! Dinur/paper/costdecode.tex eq:cutoff. Physical success estimate
for both orientations and every unnormalized strategy vector. -/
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
local notation "U₀" => (fun a => weight v (m.U a))
local notation "E₁" => (fun a => weight v (m.E a))

local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q d

/-- Combine the two cutoff estimates for arbitrary unnormalized strategy vectors (eq:cutoff). -/
theorem cutoff :
    (1-W.cutoff)*√(err₂ v m n) ≤
    √2*W.lineCut*√(e.rawP M N v)+W.cutoff*√(fail₂ v m n) := by
  let p := √2*W.lineCut*√(e.rawP M N v)
  have hp : 0 ≤ p := by unfold p W.lineCut; positivity
  have a := one_cutoff v d M N m q
  have b := one_cutoff (reverse v) d N M n q
  rw [turnP] at b
  have g := combine_two (sq_nonneg p) (sq_nonneg p)
    (bad_pos v m (S₂)) (bad_pos (reverse v) n (S₁))
    (pair_nn v m.failure_pos zero_le_one) (pair_nn (reverse v) n.failure_pos zero_le_one)
    W.cutoff_range.1.le (by rw [sqrt_sq hp]; exact a) (by rw [sqrt_sq hp]; exact b)
  rw [show (p^2+p^2)/2 = p^2 by ring,sqrt_sq hp,flip_pair] at g
  exact g

#print axioms cutoff
end Grove
end MIPStar.GapFormal.ScalePrice
