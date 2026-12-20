import Connes.GapFormal.MarchRestore

/-! costshift.tex. Summary arrays and their norm. -/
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

variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (D : Projectors B ι) (v : ι → ℂ)
local notation "Z" => Q × V
variable {C : Type} [Fintype C] [DecidableEq C] (report : V → I → C)

/-- Vector array of the recovered summary at each seed (sec:freegame). -/
def actual (s k : V) (c : C) :=
  (recovered T J X report s k).E c *ᵥ dataVector T D v s

/-- Vector array of the known summary at each seed (sec:freegame). -/
def certified (s : V) (c : C) :=
  (known T D report s).E c *ᵥ dataVector T D v s

omit [Fintype Q] [Fintype I] [Fintype A] [DecidableEq Q] [DecidableEq I] in
/-- The known array is measured by the joint seed and summary ticket (sec:freegame). -/
lemma ticket_eq (s : V) (c : C) :
    certified T D v report s c = (group D (ticket T report)).E (s,c) *ᵥ v := by
  have e : (known T D report s).E c * coarse D T.seed s =
      (group D (ticket T report)).E (s,c) := by
    change coarse D (fun b => report s (T.answer b)) c * coarse D T.seed s =
      coarse D (ticket T report) (s,c)
    rw [part_diag,part_diag,part_diag,diag_mul]
    refine congrArg (diag D) (funext fun b => ?_)
    by_cases h : T.seed b = s
    · simp [ticket,h]
    · simp [ticket,h]
  rw [certified,dataVector,mulVec_mulVec,e]

variable {J X D} {M : Projectors (Q × V) ι} {R : Fin 3 → Projectors (Q × V) ι}

omit [Fintype Q] [DecidableEq Q] in
/-- Charge squared distance of the two arrays to the total signed penalty (sec:freegame). -/
lemma measured (h : Apart J D) (g : Apart X D) (k : V) :
    ∑ s, ∑ c, N₂ (actual T J X D v report s k c - certified T D v report s c) ≤
      2 * ∑ b, penalty T J X D v b k := by
  rw [← restore_total,mul_sum]
  refine sum_le_sum fun s _ => ?_
  simp only [actual,certified,opposite (dataVector T D v s) (restore_apart T report h g s k)]
  exact mul_le_mul_of_nonneg_left (restore_charge T v report h g s k) (by norm_num)

/-- Average the summary comparison over the private tape (sec:freegame). -/
theorem labels (h : Apart J D) (g : Apart X D) (hm : Apart J M) (gm : Apart X M)
    (hr : ∀ i, Apart J (R i)) (gr : ∀ i, Apart X (R i)) :
    √((U V).E fun k => ∑ s, ∑ c, N₂
      (actual T J X D v report s k c - certified T D v report s c)) ≤
      √2 * bill T J X D v M R := by
  refine (sqrt_le_sqrt ((U V).mono (measured T v report h g))).trans ?_
  rw [Draw.scale,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (recover T v h g hm gm hr gr) (sqrt_nonneg _)

#print axioms ticket_eq
#print axioms labels
end MIPStar.GapFormal.ScalePrice.Travel
