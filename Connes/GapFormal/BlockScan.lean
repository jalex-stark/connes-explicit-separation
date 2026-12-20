import Connes.GapFormal.BlockCard

/-! costscaleprice.tex. Aggregate simultaneous bounds over points. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 270000
set_option maxRecDepth 512

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Bill
variable {Q : Grid}

variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (fit : Fits Q (Ramp.spectra S h))
include fit

omit [Field F] in
/-- The common rule pairs any two sampled spectra (sec:scaleprice). -/
lemma paired_scan (x : Point F) (l : Line F) (y : Point F) (w : Line F) :
    Paired (pinch_pos (S.P x l) h) (pinch_pos (S.P y w) h) Q :=
  ⟨test_fits S h fit x l,test_fits S h fit y w,fun i j => fit.joint (x,l,i) (y,w,j)⟩

/-- Bound the within-point variance by the blended directional budget (sec:scaleprice). -/
lemma within_cap : Q.normInt (withinPt S h) ≤ blend * D₀ S H := by
  have e := (Pts).mono fun x => cond_bound h (S.lines x) (S.P x)
    (fun i j => paired_scan S h fit x i x j)
  rw [Draw.scale,delta_average h S] at e
  unfold withinPt
  rw [Grid.norm_draw]
  exact e

/-- Retain the discarded cost in the within-point variance estimate (sec:scaleprice). -/
lemma within_end : 2*Q.normInt (withinPt S h) ≤ 2*D₀ S H - (1-1/t)*A₀ S H := by
  have e := (Pts).mono fun x => cond_lost h (S.lines x) (S.P x)
    (fun i j => paired_scan S h fit x i x j)
  simp only [Draw.sub,Draw.scale,delta_average h S] at e
  unfold withinPt
  rw [Grid.norm_draw]
  exact e

/-- Bound the energy at the point means by the discarded cost (sec:scaleprice). -/
lemma point_energy : Q.normInt (atEnergy S h) ≤ A₀ S H/t := by
  unfold atEnergy atPoint bary
  rw [Grid.norm_draw]
  refine ((Pts).mono fun x => off_cost h (S.lines x) (S.P x)
    (test_fits S h fit x)).trans_eq ?_
  simp only [A₀,div_eq_mul_inv,Draw.scale']

#print axioms within_cap
#print axioms within_end
#print axioms point_energy
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
