import Connes.GapFormal.MarchReflect

/-! costshift.tex. Opposite data and joint readouts. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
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

/-- The joint and opposite data fields for a single old player (sec:freegame). -/
structure Tags (Q V I A B : Type) [AddCommGroup V] where
  scheme : Scheme Q V
  ask : V → Q
  label : A → Q × V
  old : A → I
  seed : B → V
  answer : B → I

variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (D : Projectors B ι) (v : ι → ℂ)
local notation "Z" => Q × V

/-- Extract the question component of a joint answer (sec:freegame). -/
def item (a : A) := (T.label a).1
/-- Compute the question associated to the opposite seed (sec:freegame). -/
def index (b : B) := T.ask (T.seed b)
/-- Compare the joint label to the question and answer given by the data (sec:freegame). -/
def compare (a : A) (b : B) := mismatch (item T a,T.old a) (index T b,T.answer b)
/-- Cost of disagreement with the opposite data (sec:freegame). -/
def copy := risk J D v (compare T)

omit [Fintype V] [Fintype I] [DecidableEq V] in
/-- Cost of transferring the question from opposite data (sec:freegame). -/
lemma copy_le {J : Projectors A ι} {D : Projectors B ι} (h : Apart J D) :
    risk (group J (item T)) (group D (index T)) v mismatch ≤ copy T J D v := by
  rw [readout v h]
  refine risk_mono v J D ?_
  intro a b
  simp only [compare,mismatch,decide_eq_true_eq]
  exact fun hn he => hn (congrArg Prod.fst he)

/-- Signed difference after selecting the question using the opposite measurement (sec:freegame). -/
def moved (q : Q) (k : V) :=
  walk T.scheme X q k *ᵥ coarse D (index T) q *ᵥ v -
    signed T.scheme (group J T.label) q k *ᵥ v

omit [Fintype I] in
/-- Control the displacement caused by changing the question projector (sec:freegame). -/
lemma moved_sq {J : Projectors A ι} {D : Projectors B ι} (h : Apart J D) (k : V) :
    (∑ q, N₂ (moved T J X D v q k -
      cost T.scheme (group J T.label) X v q k)) ≤ 2*copy T J D v := by
  have b (q : Q) : branch (group J T.label) q = coarse J (item T) q :=
    congrArg (fun P : Projectors Q ι => P.E q) (regroup J T.label Prod.fst)
  simp only [moved,cost,b,sub_sub_sub_cancel_right,← mulVec_sub,walk,sq_unit (obs_unit _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (copy_le T v h) (by norm_num : (0:ℝ) ≤ 2))
  rw [mis_symm v (h.coarsen _ _),← opposite v (h.coarsen _ _).symm]
  exact le_rfl

#print axioms moved_sq
end MIPStar.GapFormal.ScalePrice.Travel
