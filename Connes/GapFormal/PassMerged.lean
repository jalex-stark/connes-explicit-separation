import Connes.GapFormal.PassArray

/-! sec:packed. The merged seed and summary comparison at 11. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Passage
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 280000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel

variable {Q W V I O A B C ι : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (P : Projectors A ι) (D : Projectors B ι) (v : ι → ℂ)

/-- Compare both the seed and summary in one event (sec:packed). -/
def disagree (a : A) (b : B) := mismatch (ticket S g a) (ticket T f b)
/-- Cost of the merged seed and summary event (sec:packed). -/
def merged := risk P D v (disagree T S f g)

variable {P D}

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [DecidableEq Q] [DecidableEq W]
  [DecidableEq I] [DecidableEq O] in
/-- The merged comparison controls the distance of the two known arrays (sec:packed). -/
lemma both (h : Apart P D) :
    length (certified S P v g) (certified T D v f) = √2 * √(merged T S f g P D v) := by
  simp only [length,ticket_eq]
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have e := opposite v (h.coarsen (ticket S g) (ticket T f))
  rw [Fintype.sum_prod_type,readout v h] at e
  exact congrArg Real.sqrt e

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq I] [DecidableEq O] in
/-- A seed mismatch alone costs at most the merged event (sec:packed). -/
lemma seeds (h : Apart P D) :
    risk (group P S.seed) (group D T.seed) v mismatch ≤ merged T S f g P D v := by
  rw [readout v h]
  refine risk_mono v P D ?_
  intro a b
  simp only [disagree,mismatch,decide_eq_true_eq,ticket]
  exact fun e he => e (congrArg Prod.fst he)

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [DecidableEq Q] [DecidableEq W]
  [DecidableEq I] [DecidableEq O] in
/-- Change the input seed projection under a common measurement (sec:packed). -/
lemma first (h : Apart P D) (H : V → Projectors C ι) :
    length (see H (dataVector S P v)) (see H (dataVector T D v)) ≤
      √2 * √(merged T S f g P D v) := by
  rw [isometry,← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine sqrt_le_sqrt ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (seeds T S f g v h)
    (by norm_num : (0:ℝ) ≤ 2))
  have e := opposite v (h.coarsen S.seed T.seed)
  simp only [dataVector,group] at e ⊢
  exact e.le

#print axioms both
#print axioms first
end MIPStar.GapFormal.ScalePrice.Passage
