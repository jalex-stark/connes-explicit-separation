import Connes.GapFormal.PanelFace

/-! sec:packed. One local fee in either orientation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Panel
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
open Passage
open Incidence (Pairing Design Label)

variable {Q V I C A B ι κ τ : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (l : Actor ι τ) (r : Actor κ τ)
    (T : Face Q V I C A B) (J X : Projectors A ι) (D M : Projectors B κ)
    (R : Fin 3 → Projectors B κ) (v : τ → ℂ)

/-- Record local comparison costs on two commuting factors (sec:packed). -/
def side := fees T (pvm l J) (pvm l X) (pvm r D) (pvm r M) (fun i => pvm r (R i)) v

omit [Fintype I] in
/-- Bound the averaged recovery penalty by the combined local price (sec:packed). -/
lemma bound (h : Opposite l r) :
    √((U V).E (Passage.charge T.toTags (pvm r D) v (pvm l J) (pvm l (group X T.spin)))) ≤
      (side l r T J X D M R v).total := by
  have a := split_sides l r J M h
  have b := split_sides l r X M h
  have c := fun i => split_sides l r J (R i) h
  have d := fun i => split_sides l r X (R i) h
  rw [← lift_group,side,← statement T v a c d]
  exact Travel.recover T.toTags v (split_sides l r J D h)
    ((split_sides l r X D h).coarseL T.spin) (a.coarseR T.twin)
    (b.coarsen T.spin T.twin) (fun i => (c i).coarseR T.twin)
    (fun i => (d i).coarsen T.spin T.twin)

variable (u : ι × κ → ℂ) (w : κ × ι → ℂ)
/-- Compute the four charges in the original player order (sec:packed). -/
def normal : Charges where
  data := event u J D (testD T)
  mirror := event u J M (testM T)
  joint := ∑ i, event u J (R i) (testJ T i)
  spin := ∑ i, event u X (R i) (testX T i)

/-- Compute the charges with the two roles exchanged (sec:packed). -/
def inverse : Charges where
  data := event w D J (fun b a => testD T a b)
  mirror := event w M J (fun b a => testM T a b)
  joint := ∑ i, event w (R i) J (fun b a => testJ T i a b)
  spin := ∑ i, event w (R i) X (fun b a => testX T i a b)

omit [Fintype Q] [Fintype V] [Fintype I] in
/-- Identify the left-to-right lifted costs with the original events (sec:packed). -/
lemma normal_eq :
    side (left κ) (right ι) T J X D M R u = normal T J X D M R u := by
  simp only [side,fees,played,normal]

omit [Fintype Q] [Fintype V] [Fintype I] in
/-- Identify the right-to-left lifted costs with the reversed events (sec:packed). -/
lemma inverse_eq :
    side (right κ) (left ι) T J X D M R w = inverse T J X D M R w := by
  simp only [side,fees,played_rev,inverse]

#print axioms bound
#print axioms normal_eq
#print axioms inverse_eq
end MIPStar.GapFormal.ScalePrice.Panel
