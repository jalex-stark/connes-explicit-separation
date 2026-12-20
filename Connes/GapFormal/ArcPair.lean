import Connes.GapFormal.ArcDetect

/-! costtranscript.tex. Apply the successful-label detection estimate to the powered seed. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Stage
variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)

open Wide (V Answer Lines through readAt Outcome)
variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι) (Q : Projectors (Outcome F) κ)
  (U : Full F ι) (D : Full F κ) (a b : Outcome F → F)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

/-- Rejection of the original powered game on the two extracted records (sec:sums). -/
def old (i j : Outcome F) :=
  reject (original e) p.1 p.2 (recover r e i) (recover r e j)

/-- Failure mass of the first decoder measurement (sec:sums). -/
def miss (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι) :=
  N₂ (failL P Option.isSome *ᵥ u)

include P in
omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- The right decoder failure equals left failure on the reversed vector (sec:sums). -/
lemma miss_reverse :
    N₂ (failR Q Option.isSome *ᵥ u) = miss (reverse u) Q := by
  rw [miss,right_event P Q,left_event Q P]
  exact (reversed_event P Q u (fun _ j => !(Option.isSome j))).symm

/-- Bound rejection by both decoder failures and the mean successful comparison (sec:sums). -/
theorem at_pair (q : Fintype.card F = 2^18) (v : First.Weight F → ℝ)
    (h : ∀ w, err u P Q Option.isSome Option.isSome
      (target r e c p w false) (target r e c p w true) ≤ 99/100*v w) :
    event u P Q (old r e p) ≤ miss u P+miss (reverse u) Q+(Wts).E v := by
  have k := detect P Q Option.isSome Option.isSome u (Wts)
    (fun w => target r e c p w false) (fun w => target r e c p w true)
    (old r e p) (fun i j a _ _ =>
      First.separate r e c p q (a:=i) (b:=j) (by simpa [old,reject] using a))
  rw [miss_reverse u P Q] at k
  simp only [Stack.mismatch_event,fraction] at k
  have l := (Wts).mono h
  rw [Draw.scale] at l
  unfold err at l
  unfold miss
  unfold miss at k
  linarith only [k,l]

#print axioms at_pair
end MIPStar.GapFormal.ScalePrice.First.Arc
