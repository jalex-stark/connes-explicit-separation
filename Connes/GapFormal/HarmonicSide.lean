import Connes.GapFormal.HarmonicStack

/-! costblock.tex. Two bounds by the same directional end energy. -/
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

open Real
variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)


/-- Express the missed cost as mean squared mass outside the corresponding outcome (sec:flow). -/
lemma miss_eq (Z : F → Op ι) (g : ∀ i, (Z i)ᴴ = Z i) :
    missed p T Z = p.E (fun j => ∑ i, sqF (Z i*(1-(T j).E i))) := by
  have v (i : F) (j : A) : sqF (Z i*(1-(T j).E i)) =
      tr ((1-(T j).E i)*(Z i)^2) := by
    have o := orth_complement (orth (T j) i)
    rw [hs_right _ (g i),o.star,o.sq]
  simp only [missed,Leakage.avg,Draw.sum,v,← mixed_trace,m_right,m_sub,m_const]

/-- Average discarded block mass for two independent directions (sec:flow). -/
def border (u : ℝ) := p.E fun j => p.E fun l =>
  ∑ i, sqF (slice Q h (T l) i u*(1-(T j).E i))

/-- Bound mismatch of the retained means by average discarded mass (sec:flow). -/
lemma side_le (u : ℝ) : side Q h p T u ≤ border Q h p T u := by
  rw [side,miss_eq p T _ (fun i => (kept_nn Q h p T u i).posSemidef.isHermitian.eq)]
  refine p.mono fun j => ?_
  rw [Draw.sum]
  refine sum_le_sum fun i _ => ?_
  rw [kept,← m_right]
  exact sub_nonneg.mp (mpos p _)

/-- Each block image is dominated by the whole image (sec:flow). -/
lemma slice_le (P : Projectors F ι) (u : ℝ) (i : F) :
    slice Q h P i u ≤ sample Q h P u := by
  rw [slice_eq]
  exact part_le (sample_pos Q h P u) (orth P i) (sample_comm Q h P i u)

/-- Twice the discarded mass bounds local mismatch of the mean (sec:flow). -/
lemma gap_le (u : ℝ) : gapCost Q h p T u ≤ 2*border Q h p T u := by
  refine (local_mix p T p (fun j => sample Q h (T j) u)).trans ?_
  rw [border,p.flip p,← Draw.scale]
  refine p.mono fun l => ?_
  have g := mismatch_lb (sample_pos Q h (T l) u) p T (fun i => slice Q h (T l) i u)
    (fun i => slice_pos Q h (T l) i u) (slice_le Q h (T l) u)
  rw [miss_eq p T _ (fun i => (slice_pos Q h (T l) i u).posSemidef.isHermitian.eq)] at g
  simpa only [slice_eq,resolve_r,sub_self,zero_add] using g

#print axioms side_le
#print axioms gap_le
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
