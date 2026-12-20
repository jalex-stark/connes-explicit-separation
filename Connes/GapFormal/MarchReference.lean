import Connes.GapFormal.MarchMirror

/-! costshift.tex. Three opposite reference prompts. -/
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

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] {J M : Projectors (Q × V) ι} {X : Projectors V ι} (v : ι → ℂ)
    (z : Q × V)
variable (R : Fin 3 → Projectors (Q × V) ι)

/-- Compare a restricted joint readout with its reference (sec:freegame). -/
def checkJ (i : Fin 3) (a b : Z) := mismatch (K.test i a) (K.ref i b)
/-- Compare one vector block with the corresponding reference block (sec:freegame). -/
def checkX (i : Fin 3) (u : V) (b : Z) := mismatch (K.block i u) (K.block i b.2)

/-- Total of the three joint reference errors (sec:freegame). -/
def refsJ (J : Projectors (Z) ι) := ∑ i, risk J (R i) v (checkJ K i)
/-- Total of the three block reference errors (sec:freegame). -/
def refsX (X : Projectors V ι) := ∑ i, risk X (R i) v (checkX K i)

/-- Use both comparisons to pay for one restricted disagreement (sec:freegame). -/
lemma reference (i : Fin 3) (h : Apart J (R i)) (g : Apart X (R i)) :
    √(risk X (group J (K.test i)) v (K.bad i)) ≤
    √(2*risk J (R i) v (checkJ K i)) + √(risk X (R i) v (checkX K i)) := by
  refine (transfer v X (h.coarsen (K.test i) (K.ref i)) (K.bad i)).trans ?_
  rw [readout _ h,risk_right _ g]
  refine add_le_add le_rfl (sqrt_le_sqrt (risk_mono _ _ _ ?_))
  intro u b hb
  simp only [checkX,mismatch,decide_eq_true_eq]
  intro he
  rw [K.agree i b u he] at hb
  contradiction

/-- Sum the reference estimates over the three blocks (sec:freegame). -/
lemma references (h : ∀ i, Apart J (R i)) (g : ∀ i, Apart X (R i)) :
    √(∑ i, risk X (group J (K.test i)) v (K.bad i)) ≤
    √(2*refsJ K v R J) + √(refsX K v R X) := by
  rw [refsJ,mul_sum]
  exact Signal.sum_triangle
    (fun i => mul_nonneg (by norm_num) (risk_nn v J (R i) (checkJ K i)))
    (fun i => risk_nn v X (R i) (checkX K i))
    (fun i => (sqrt_le_iff.mp (reference K v R i (h i) (g i))).2)

#print axioms references
end MIPStar.GapFormal.ScalePrice.Travel
