import Connes.GapFormal.FolioAgree
import Connes.GapFormal.SyncSwap
import Connes.GapFormal.Control

/-! sec:packed. Padding the two kinds of spectral answer. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.StagePlay
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
open Bell Sampler Tableau
open BridgeHybrid (group mismatch)

variable {A B ι : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]

/-- Pad a square answer by a fixed extra value (sec:packed). -/
def sqr (b : B) (M : Projectors A ι) := group M (fun a => (a,b))
/-- Pad an additional answer by a fixed square value (sec:packed). -/
def extn (a : A) (N : Projectors B ι) := group N (fun b => (a,b))

/-- Evaluate each padded square outcome (sec:packed). -/
lemma sqr_eq (b : B) (M : Projectors A ι) (a : A × B) :
    (sqr b M).E a = if b = a.2 then M.E a.1 else 0 := by
  rcases a with ⟨u,v⟩
  by_cases e : b = v <;> simp [sqr,group,BridgeHybrid.part,e]

/-- Evaluate each padded additional outcome (sec:packed). -/
lemma extn_eq (a : A) (N : Projectors B ι) (b : A × B) :
    (extn a N).E b = if a = b.1 then N.E b.2 else 0 := by
  rcases b with ⟨u,v⟩
  by_cases e : a = u <;> simp [extn,group,BridgeHybrid.part,e]

omit [DecidableEq ι] in
/-- Remove the left padding condition from a nonzero product (sec:packed). -/
lemma omit_l {h : Prop} [Decidable h] {U₀ V₀ : Op ι}
    (e : (if h then U₀ else 0) * V₀ ≠ 0) : U₀ * V₀ ≠ 0 := by
  by_cases a : h <;> simp [a] at e ⊢
  exact e

omit [DecidableEq ι] in
/-- Remove the right padding condition from a nonzero product (sec:packed). -/
lemma omit_r {h : Prop} [Decidable h] {U₀ V₀ : Op ι}
    (e : U₀ * (if h then V₀ else 0) ≠ 0) : U₀ * V₀ ≠ 0 := by
  by_cases a : h <;> simp [a] at e ⊢
  exact e

#print axioms sqr_eq
#print axioms extn_eq
#print axioms omit_l
#print axioms omit_r
end MIPStar.GapFormal.ScalePrice.StagePlay
