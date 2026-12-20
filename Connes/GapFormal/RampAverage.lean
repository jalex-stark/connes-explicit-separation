import Connes.GapFormal.RampSpectral

/-! Averaging cutoffs in costscaleprice.tex, first at a point then
across all points. -/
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

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

/-- Average a finite family of matrix paths at each parameter (sec:scaleprice). -/
def bary (p : Draw A) (f : A → ℝ → Op ι) (u : ℝ) := mix p.w fun i => f i u

omit [DecidableEq ι] [Fintype ι] in
/-- Finite averaging preserves continuity of the paths (sec:scaleprice). -/
lemma bary_cont (p : Draw A) (f : A → ℝ → Op ι) (c : ∀ i, Continuous (f i)) :
    Continuous (bary p f) :=
  continuous_finset_sum _ fun i _ => continuous_const.smul (c i)

omit [DecidableEq ι] [Fintype ι] in
/-- A common continuous weighting of each path passes through averaging (sec:scaleprice). -/
lemma bary_weight (p : Draw A) (f : A → ℝ → Op ι) (r : ℝ → ℝ)
    (c : ∀ i, Continuous (fun u => r u • f i u)) :
    Continuous (fun u => r u • bary p f u) := by
  simp_rw [bary,← m_scale]
  exact bary_cont p (fun i u => r u • f i u) c

omit [DecidableEq ι] in
/-- Average the right derivative identities with their correction terms (sec:scaleprice). -/
lemma bary_d (p : Draw A) {f g : A → ℝ → Op ι} (d : ∀ i,
    HasDerivWithinAt (f i) (speed u • (f i u-g i u)) (Ioi u) u) :
    HasDerivWithinAt (bary p f)
      (speed u • (bary p f u - bary p g u)) (Ioi u) u := by
  unfold bary
  rw [← m_sub,← m_scale]
  exact HasDerivWithinAt.fun_sum (A := fun i v => p.w i • f i v) fun i _ =>
    (d i).const_smul (p.w i)

/-- Averages of admissible path pairs remain admissible (sec:scaleprice). -/
theorem bary_path (p : Draw A) {f g : A → ℝ → Op ι} (h : ∀ i, Path (f i) (g i)) :
    Path (bary p f) (bary p g) where
  cont := bary_cont p f fun i => (h i).cont
  weighted := bary_weight p f _ fun i => (h i).weighted
  radial := bary_weight p f _ fun i => (h i).radial
  pos u := mix_nn p.pos _ fun i => (h i).pos u
  le u l := mix_le p.pos p.total _ fun i => (h i).le u l
  hard u := mix_nn p.pos _ fun i => (h i).hard u
  deriv u k := bary_d p fun i => (h i).deriv u k

#print axioms bary_path
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
