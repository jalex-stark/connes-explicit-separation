import Connes.GapFormal.Tracks
import Connes.GapFormal.ReportGrouping

/-! Dinur/paper/costdirect.tex eq:Efull. Disintegrate once at every
possible visible prefix. The full marginal stays unchanged. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler
variable (a : Sampler d X R)

open Real
variable [DecidableEq F] (c : Claims d D R) (V : X → X → D → D → Bool)

/-- A description of how the packed answers are read. U holds the past challenges, Z the rest, H
the unrevealed hash. M is a polynomial (eq:Efull). -/
structure PrefixRules (M U Z H B : Type) [Fintype U] [Fintype Z] [Fintype H]
    [DecidableEq B] where
  past : Draw U
  future : Draw Z
  key : Draw H
  join : Fin 18 → U → Z × H → R
  law : ∀ j g, past.E (fun u => (future.product key).E fun z =>
    g (join j u z)) = a.data.E g
  prev : T → Fin 18 → U → X
  same : ∀ i j u z, a.short i (join j u z) j = prev i j u
  total : M → F
  eval : Fin 18 → Z → M → F
  tag : H → M → B
  roots : ∀ j, HS.Collision future (eval j) W.rootError
  list : HS.Collision key tag W.collision
  report : T → Fin 18 → U → D → M
  trueP : T → Fin 18 → U → L → M
  inEq : ∀ i j u z, c.truth i (join j u z) j.castSucc = fun l => total (trueP i j u l)
  outEq : ∀ i j u z, c.truth i (join j u z) j.succ = fun l => eval j z.1 (trueP i j u l)
  readHash : T → R → Fin 18 → D → B
  matched : ∀ i j u z x y, V (a.full i (join j u z)) (prev i j u) x y →
    ((c.tell i (join j u z) j.castSucc x,c.tell i (join j u z) j.succ x),
      readHash i (join j u z) j x) =
      HS.jointLabel (HS.fields total (eval j)) tag z (report i j u y)
  opposite : ∀ i j u z x y, V (prev i j u) (a.full i (join j u z)) y x →
    HS.jointLabel (HS.fields total (eval j)) tag z (report i j u y) =
    ((c.tell i (join j u z) j.castSucc x,c.tell i (join j u z) j.succ x),
      readHash i (join j u z) j x)

/-- The homogeneous two-term bound is stable under arbitrary mixtures (eq:Efull). -/
structure StageBound (T x y b : ℝ) : Prop where
  xn : 0 ≤ x
  yn : 0 ≤ y
  price : √b ≤ W.stageFee T*√x+√W.rootError*√y

namespace StageBound

/-- Average compatible stage bounds over a finite draw (eq:Efull). -/
theorem mean {K : Type} [Fintype K] (p : Draw K) {T : ℝ} {x y b : K → ℝ}
    (h : ∀ z, StageBound T (x z) (y z) (b z)) : StageBound T (p.E x) (p.E y) (p.E b) :=
  ⟨p.nn (fun z => (h z).xn),p.nn (fun z => (h z).yn),
    two_prices p (W.stageFee_nn _) (sqrt_nonneg _) (fun z => (h z).xn)
      (fun z => (h z).yn) (fun z => (h z).price)⟩

/-- Combine the two physical orientations of a stage with equal weights (eq:Efull). -/
theorem half {T x y b v w u : ℝ} (h : StageBound T x y b) (g : StageBound T v w u) :
    StageBound T ((x+v)/2) ((y+w)/2) ((b+u)/2) := by
  have e := mean coin (T:=T) (x:=fun o => if o then v else x)
    (y:=fun o => if o then w else y) (b:=fun o => if o then u else b)
    (by intro o; cases o; exact h; exact g)
  simpa only [coin_E,Bool.false_eq_true,if_false,if_true] using e

end StageBound
end Sampler
#print axioms Sampler.PrefixRules
#print axioms Sampler.StageBound.mean
#print axioms Sampler.StageBound.half
end MIPStar.GapFormal.ScalePrice
