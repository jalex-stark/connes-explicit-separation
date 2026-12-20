import Connes.GapFormal.MarchData

/-! costshift.tex. Diagonal restriction to the question on each data outcome. -/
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

/-- Signed difference at the question chosen by one data outcome (sec:freegame). -/
def target (b : B) (k : V) :=
  walk T.scheme X (index T b) k *ᵥ D.E b *ᵥ v -
    signed T.scheme (group J T.label) (index T b) k *ᵥ D.E b *ᵥ v

/-- A pointwise upper bound passes to the expectation (sec:freegame). -/
lemma cap {U₀ : Type} [Fintype U₀] (p : Draw U₀) {f : U₀ → ℝ} {b : ℝ} (h : ∀ x, f x ≤ b) :
    p.E f ≤ b := (p.mono h).trans_eq (p.const b)

section
variable {J X D}

omit [Fintype I] [DecidableEq I] in
/-- Identify the target as a projection of the moved array (sec:freegame). -/
lemma target_eq (h : Apart J D) (g : Apart X D) (b : B) (k : V) :
    target T J X D v b k = D.E b *ᵥ moved T J X D v (index T b) k := by
  have hw (q : Q) : Commute (walk T.scheme X q k) (D.E b) :=
    g.mult (fun u => sign T.scheme q u k) b
  have hs (q : Q) : Commute (signed T.scheme (group J T.label) q k) (D.E b) :=
    (h.coarseL T.label).mult _ b
  rw [moved,target,mulVec_sub,commute_vec _ (hw _).symm,commute_vec _ (hs _).symm,
    mulVec_mulVec _ (D.E b) (coarse D (index T) (index T b)),mul_part,if_pos rfl]

omit [Fintype I] [DecidableEq I] in
/-- Restrict the sum over questions to the one selected by each data outcome (sec:freegame). -/
lemma restrict (h : Apart J D) (g : Apart X D) (k : V) :
    ∑ b, N₂ (target T J X D v b k) ≤ ∑ q, N₂ (moved T J X D v q k) := by
  simp only [target_eq T v h g]
  calc
    _ ≤ ∑ b, ∑ q, N₂ (D.E b *ᵥ moved T J X D v q k) :=
      sum_le_sum fun b _ => single_le_sum (f:=fun q => N₂ (D.E b *ᵥ moved T J X D v q k))
        (fun _ _ => sq_nonnegative _) (mem_univ _)
    _ = _ := by rw [sum_comm]; simp only [total]

omit [Fintype I] in
/-- Control the selected array by its movement and the original signed energy (sec:freegame). -/
lemma selected_data (h : Apart J D) (g : Apart X D) :
    √((U V).E (fun k => ∑ b, N₂ (target T J X D v b k))) ≤
    √2*√(copy T J D v) + √(energy T.scheme (group J T.label) X v) := by
  refine (sqrt_le_sqrt ((U V).mono (restrict T v h g))).trans ?_
  refine (average (U V) (fun k q => moved T J X D v q k)
    (fun k q => cost T.scheme (group J T.label) X v q k)).trans ?_
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact add_le_add (sqrt_le_sqrt (cap _ (moved_sq T X v h))) le_rfl

end
#print axioms selected_data
end MIPStar.GapFormal.ScalePrice.Travel
