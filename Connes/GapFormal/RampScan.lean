import Connes.GapFormal.RampRetained
import Connes.GapFormal.RampDigest
import Connes.GapFormal.RampSums

/-! costscaleprice.tex. Actual law of the scalar line readout. -/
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

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee
variable {X : Op ι} (h : 0 ≤ X)

/-- Cutoff at the block diagonal part of X (sec:scaleprice). -/
def test (P : Projectors F ι) := J (pinch_pos P h)

/-- Average the cutoff over the private lines through a point (sec:scaleprice). -/
def atPoint (x : Point F) := bary (S.lines x) fun l => test h (S.P x l)

/-- The matrix G in the scale comparison (sec:scaleprice). -/
def total := bary (Pts) (atPoint S h)

/-- Index all pinched spectra by point, line and eigenvector (sec:scaleprice). -/
def spectra (i : Point F × Line F × ι) :=
  eig (pinch_pos (S.P i.1 i.2.1) h) i.2.2

/-- The two conditional means at the actual scan also have integrable hard tests
in eq:scalederivative. The same choices witness both claims. -/
theorem path_total_regular : ∃ Z, Path (total S h) Z ∧ Regular Z := by
  let p := fun x l => pinch_pos (S.P x l) h
  refine ⟨_,bary_path (Pts) (fun x => bary_path (S.lines x) fun l => path_J (p x l)),?_⟩
  exact regular_bary (Pts) fun x => regular_bary (S.lines x) fun l => regular_hard (p x l)

/-- The full mean cutoff has a path with the required correction (sec:scaleprice). -/
theorem path_total : ∃ Z, Path (total S h) Z :=
  ⟨_,bary_path (Pts) fun x => bary_path (S.lines x) fun l =>
    path_J (pinch_pos (S.P x l) h)⟩

omit [Nonempty F] in
/-- Restrict a common exact rule to one pinched spectrum (sec:scaleprice). -/
lemma test_fits {Q : Grid} (k : Fits Q (spectra S h)) (x : Point F) (l : Line F) :
    Fits Q (eig (pinch_pos (S.P x l) h)) :=
  k.sub (fun i => (x,l,i))

/-- Convert the static estimate into a simultaneous quadrature comparison (sec:scaleprice). -/
theorem from_static {K : Op ι} (s : Static S K) :
    ∃ Q : Grid, Fits Q (spectra S h) ∧
      Q.avg (fun u => score (total S h u)) ≤
      Q.avg (fun u => digest S (priceOp S K) (total S h u)) := by
  obtain ⟨Z,k,hz⟩ := path_total_regular S h
  let φ := fun u => score (total S h u) - digest S (priceOp S K) (total S h u)
  have c : Continuous (fun u => volumeWeight u * φ u) := by
    simp_rw [φ,mul_sub]
    exact (path_score k).sub (path_digest S k _)
  have e : (∫ u in (0:ℝ)..1, volumeWeight u * φ u) ≤ 0 :=
    retained_cost k hz (fun u => digest S (priceOp S K) (total S h u))
      ((path_digest S k _).intervalIntegrable 0 1)
      (fun u a => s _ (k.pos u) (k.le u a.1))
  obtain ⟨Q,m,j⟩ := exact_grid (spectra S h) φ (fun i => eig_nonneg _ _) c
  refine ⟨Q,m,sub_nonpos.mp ?_⟩
  rw [← Grid.sub]
  exact j.le.trans e

#print axioms path_total
#print axioms path_total_regular
#print axioms from_static
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
