import Connes.GapFormal.RawCovariance

/-! costenergy.tex. Split point variance into within-line and between-line covariances. -/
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
omit [DecidableEq ι]
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Slots
variable (s : Slots e L T)

variable (Y : Point F → Line F → ι → ℂ)

/-- Mean of a point and line array at each point (sec:energy). -/
def localAvg {e : Geometry F} (Y : Point F → Line F → ι → ℂ) (x : Point F) :=
  (e.lines x).mean (Y x)
/-- Restrict the array to a raw line and its sampled parameters (sec:energy). -/
def row (w : L) (i : T) := Y (s.atPt w i) (s.prompt w i)
/-- Read a point function along sampled parameters (sec:energy). -/
def sampled (f : Point F → ι → ℂ) (w : L) (i : T) := f (s.atPt w i)
/-- Average the restricted array on each line (sec:energy). -/
def perLine (w : L) := (Par).mean (s.row Y w)
local notation "U" => (localAvg (e:=e) Y)
local notation "Y₁" => (s.row Y)
local notation "U₁" => (s.sampled (localAvg (e:=e) Y))

omit [Fintype ι] in
/-- Averaging line means gives the overall point mean (sec:energy). -/
lemma global_mean : (Lns).mean (s.perLine Y) = (Pts).mean U := by
  funext i
  apply Complex.ext
  · simp only [perLine,row,localAvg,(mean_coords ..).1]
    exact (s.incidence (fun x w => (Y x w i).re)).symm
  · simp only [perLine,row,localAvg,(mean_coords ..).2]
    exact (s.incidence (fun x w => (Y x w i).im)).symm

/-- Recover variance of the conditional point mean through the two covariance terms (sec:energy). -/
lemma cov_identity :
    (Lns).E (fun w => cov (Par) (U₁ w) (Y₁ w)) +
      cov (Lns) (s.along U) (s.perLine Y) = var (Pts) U := by
  rw [show s.along U = (fun w => (Par).mean (U₁ w)) by rfl]
  unfold perLine
  rw [split_cov]
  change (Lns).E _ - ip ((Lns).mean (s.along U)) ((Lns).mean (s.perLine Y)) = _
  rw [s.along_mean,s.global_mean,var]
  congr 1
  unfold sampled row
  rw [← s.incidence (fun x w => ip (U x) (Y x w))]
  simp only [← Draw.mean_ip,localAvg,ip_self]

/-- Conditioning the sampled point array preserves the total variance decomposition (sec:energy). -/
lemma slot_sum (f : Point F → ι → ℂ) :
    (Lns).E (fun w => var (Par) (s.sampled f w)) + var (Lns) (s.along f) =
      var (Pts) f := by
  have a := var_split (s.sampled f)
  change _ + var (Lns) (s.along f) = _ - N₂ ((Lns).mean (s.along f)) at a
  rw [s.along_mean] at a
  unfold sampled at a
  rwa [s.mass (fun x => N₂ (f x))] at a

/-- Relate the two line variances to the two conditional point variances (sec:energy). -/
lemma row_sum :
    (Lns).E (fun w => var (Par) (Y₁ w)) + var (Lns) (s.perLine Y) =
      var (Pts) U + (Pts).E (fun x => var (e.lines x) (Y x)) := by
  have a := var_split Y₁
  change _ + var (Lns) (s.perLine Y) = _ - N₂ ((Lns).mean (s.perLine Y)) at a
  rw [s.global_mean] at a
  rw [a]
  simp only [var,Draw.sub,← s.incidence (fun x w => N₂ (Y x w)),row,localAvg]
  ring

#print axioms cov_identity
#print axioms row_sum
end Slots
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
