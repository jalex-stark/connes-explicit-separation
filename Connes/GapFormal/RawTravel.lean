import Connes.GapFormal.RawMoves

/-! costweighted.tex and costenergy.tex. Supply harmonic motion for the same scanner. -/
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

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

open Block Ramp
namespace Probe
variable [DecidableEq F] {s : Slots e L T} {M : Instruments F ι} (p : Probe s M B)
local notation "S₁" => (scan e M)
variable {H : Op ι} (a : 0 ≤ H)

open Harmonic
variable (Q : Scheme)

include p in
/-- Bound raw harmonic line variation including the embedding factor (sec:weighted). -/
lemma harmonic_line (k : Book Q a (scan e M)) :
    Q.avg (fun u => s.lineVar (Harmonic.observed Q a S₁ u)) ≤ 2*(err * energy S₁ H) := by
  rw [energy_off S₁ a.posSemidef.isHermitian.eq]
  rw [show (S₁).lines = e.lines from rfl,
    s.incidence (fun x w => sqF (off ((S₁).P x w) H)),← Draw.scale,← Draw.scale]
  unfold Slots.lineVar Harmonic.observed
  rw [Grid.draw]
  apply (Lns).mono
  intro w
  simp only [p.observed]
  apply Sample.line_bound' Q a (p.Q w) (Par) (p.read w) (p.collision w)
  intro i j
  rw [← p.observed,← p.observed]
  exact k.pair _ _ _ _

/-- Integrate the incidence estimate for the harmonic samples (sec:weighted). -/
lemma harmonic_move :
    √(Q.avg (variety Q a S₁)) ≤
      √(Q.avg (fun u => s.lineVar (Harmonic.observed Q a S₁ u))) +
      √(rep * (Q.avg (variety Q a S₁) + Q.avg (intra Q a S₁))) := by
  rw [← Grid.add,← Grid.mul]
  exact lift_avg Q (fun u => s.matrix (Harmonic.observed Q a S₁ u))
    (fun _ => (Lns).nn fun _ => mpos _ _) (fun _ => mul_nonneg (by norm_num [rep])
      (add_nonneg (variety_nn Q a S₁ _) (intra_nn Q a S₁ _)))

include p in
/-- Provide the harmonic movement estimate for the raw measurements (sec:weighted). -/
theorem travel : Travel S₁ := by
  intro H a Q k
  exact (harmonic_move (s:=s) a Q).trans
    (add_le_add (sqrt_le_sqrt (p.harmonic_line a Q k)) le_rfl)

#print axioms travel
end Probe
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
