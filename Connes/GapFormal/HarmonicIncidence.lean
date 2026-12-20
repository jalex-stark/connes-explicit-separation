import Connes.GapFormal.HarmonicMotion

/-! costblock.tex. Two parameters of one prompt, with the factor two from eq:embed. -/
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


omit [Field F] [DecidableEq F] in
/-- Bound integrated line variance using the harmonic embedding and rare collisions (eq:embed). -/
lemma line_bound' [DecidableEq B] (C : Projectors A ι)
    (p : Draw F) (f : F → A → B) (r : HS.Collision p f Grove.h)
    (k : ∀ i j, Link (pinch_pos (HS.coarse C (f i)) h)
      (pinch_pos (HS.coarse C (f j)) h) Q) :
    Q.avg (fun u => varM p (fun i => sample Q h (HS.coarse C (f i)) u)) ≤
      2*(Grove.h * p.E (fun i => sqF (off (HS.coarse C (f i)) H))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Prompt.fixed_bound C p f H r) (by norm_num))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← Grid.mul,← two_draws p (Prompt.fixed C f H),← Draw.scale]
  simp_rw [← two_draws p (fun i => sample Q h (HS.coarse C (f i)) _),Grid.draw]
  refine p.mono fun i => ?_
  rw [← Draw.scale]
  refine p.mono fun j => ?_
  simpa only [Matrix.mul_one,Matrix.one_mul] using lipschitz _ _ Q (k i j) 1

variable (l : e₀.lines = through c) (r : Prompt.Rare c e₀) (k : Book Q h (scan e₀ N))
include l r k

/-- Charge the line variance to twice the collision fraction times the energy (eq:embed). -/
lemma line_energy :
    Q.avg (fun u => Prompt.lineLoss c (observed Q h S₁ u)) ≤ 2*(Grove.h * energy S₁ H) := by
  rw [energy_off S₁ h.posSemidef.isHermitian.eq]
  have j : (S₁).lines = through c := l
  rw [j,through_E c (fun x w => sqF (off ((S₁).P x w) H)),← Draw.scale,← Draw.scale]
  unfold Prompt.lineLoss
  rw [Grid.draw]
  apply (Lns).mono
  intro w
  let f t := e₀.scalar (point c w t)
  exact line_bound' Q h (N.line w) (Par) f (r w) fun i j =>
    k.pair (point c w i) w (point c w j) w

/-- Control variation between points by energy and within-point variance (eq:embed). -/
theorem motion [CharP F 2] (q : Fintype.card F = 2^18) :
    √(Q.avg (variety Q h S₁)) ≤ √(2*(Grove.h * energy S₁ H)) +
      √(W.s₀ * (Q.avg (variety Q h S₁) + Q.avg (intra Q h S₁))) :=
  (overall Q h S₁ c l q).trans (add_le_add
    (sqrt_le_sqrt (line_energy Q h c e₀ N l r k)) le_rfl)

#print axioms motion
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
