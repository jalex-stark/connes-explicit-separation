import Connes.GapFormal.HarmonicCompress

/-! costblock.tex eq:blockloss. A single finite rule for all the
pinched matrices and their pieces at the fixed starting matrix. -/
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


/-- Embed the entire pinching (eq:blockloss). -/
def sample (u : ℝ) := image (pinch_pos P h) Q u
/-- Embed the block at one letter (eq:blockloss). -/
def slice (i : F) (u : ℝ) := image (Flow.part_pos H P h i) Q u

/-- Exact moments for the complete pinching and all individual blocks (eq:blockloss). -/
structure Rule : Prop where
  total : Exact Q (eig (pinch_pos P h))
  piece : ∀ i, Exact Q (eig (Flow.part_pos H P h i))

/-- One rule for all prompts, blocks and paired spectra (eq:blockloss). -/
structure Book (S : Scan F ι) : Prop where
  rule : ∀ x l, Rule Q h (S.P x l)
  pair : ∀ x l y r, Link (pinch_pos (S.P x l) h) (pinch_pos (S.P y r) h) Q

/-- List the full spectrum and one spectrum per outcome (eq:blockloss). -/
def spectrumList (i : Option F × ι) : ℝ :=
  match i.1 with
  | none => eig (pinch_pos P h) i.2
  | some j => eig (Flow.part_pos H P h j) i.2

/-- Construct a finite common rule for the entire family of tests (eq:blockloss). -/
theorem exists_book (S : Scan F ι) : ∃ W : Scheme, Book W h S := by
  let s (i : Point F × Line F × Option F × ι) := spectrumList h (S.P i.1 i.2.1) i.2.2
  obtain ⟨W,k⟩ := exact_scheme s
  have l (x : Point F) (w : Line F) : Rule W h (S.P x w) :=
    ⟨fun i j => k (x,w,none,i) (x,w,none,j),
      fun p i j => k (x,w,some p,i) (x,w,some p,j)⟩
  exact ⟨W,l,fun x w y r =>
    ⟨(l x w).total,(l y r).total,fun i j => k (x,w,none,i) (y,r,none,j)⟩⟩

/-- The image of a pinching commutes with each projector (eq:blockloss). -/
lemma sample_comm (i : F) (u : ℝ) : P.E i*sample Q h P u = sample Q h P u*P.E i :=
  image_comm _ Q ((pinch_left P H i).trans (pinch_right P H i).symm) u

/-- The full image is positive (eq:blockloss). -/
lemma sample_pos (u : ℝ) : 0 ≤ sample Q h P u := image_nn _ Q u

/-- Each individual block image is positive (eq:blockloss). -/
lemma slice_pos (i : F) (u : ℝ) : 0 ≤ slice Q h P i u := image_nn _ Q u

#print axioms exists_book
#print axioms sample_comm
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
