import Connes.GapFormal.PassPrivate

/-! costshift.tex. A strategy for the old game on any shared branch. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Passage
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)

variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (J : Projectors A ι) (L : Projectors B κ) (X : Projectors V ι) (Y : Projectors V κ)
    (p : Twist V) (d : Fiber p T.ask T.scheme) (e : Fiber p S.ask S.scheme)
    (v : ι × κ → ℂ)

/-- Rejection by the original summary comparison at a fixed seed (sec:freegame). -/
def loses (s : V) (i : I) (o : O) := mismatch (f s i) (g s o)

/-- Lower loss on the old questions, with any subnormalization of the shared vector
(sec:freegame). -/
def Prior (a : V → Q) (b : V → W) (f : V → I → C) (g : V → O → C) (δ : ℝ) :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (w : ι × κ → ℂ) (M : Q → Projectors I ι) (N : W → Projectors O κ),
    δ*N₂ w ≤ (U V).E (fun s => event w (M (a s)) (N (b s)) (loses f g s))

/-- Loss of the private strategy before shifting the vector (sec:freegame). -/
def before (r s k l : V) :=
  event v (privateRead T J X p d r k (T.ask s)) (privateRead S L Y p e r l (S.ask s))
    (loses f g s)

/-- Disagreement of recovered summaries on a given input (sec:freegame). -/
def result (s k l : V) := event v (shift T f J X k s) (shift S g L Y l s) mismatch
/-- Apply the common translation on both tensor factors (sec:freegame). -/
def shiftedVector (r s : V) := (move X p (s+r) ⊗ₖ move Y p (s+r)) *ᵥ v

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Identify private loss with the recovered comparison after moving the state (sec:freegame). -/
lemma coupling (r s k l : V) :
    before T S f g J L X Y p d e v r s (s+k) (s+l) =
    result T S f g J L X Y (shiftedVector X Y p v r s) s k l := by
  have a := BridgeHybrid.event_group v (privateRead T J X p d r (s+k) (T.ask s))
    (privateRead S L Y p e r (s+l) (S.ask s)) (f s) (g s) mismatch
  refine a.symm.trans ?_
  simp only [event,shifted,result,shiftedVector,BridgeJoin.pair_factor]

#print axioms Prior
#print axioms coupling
end MIPStar.GapFormal.ScalePrice.Passage
