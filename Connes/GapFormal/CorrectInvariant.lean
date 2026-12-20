import Connes.GapFormal.CorrectMotion

/-! costdirections.tex. Invariant for the choice minimizing the remaining error. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Correction
open Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss


/-- Keep K fixed at the starting size while trimming and correcting (sec:directions). -/
structure Stable (f : FunctionOn F) (K : ℝ) (g : FunctionOn F) (S : Finset F) : Prop where
  initial : 13108 ≤ K
  bound : (#S:ℝ) ≤ K
  kept : reserve K (error g S) ≤ (#S:ℝ)
  moved : distance f g + 6*error g S ≤ 1/2

variable {f g : FunctionOn F} {K : ℝ} {S : Finset F}

/-- A stable pair keeps at least 4456 directions (sec:directions). -/
lemma Stable.count (h : Stable f K g S) : 4456 ≤ #S := by
  exact_mod_cast (reserved h.initial (error_nn g S)).trans h.kept

/-- A stable direction set is nonempty (sec:directions). -/
lemma Stable.nonempty (h : Stable f K g S) : S.Nonempty := by
  have t := h.count
  exact card_pos.mp (by omega)

/-- Trimming at one tenth keeps enough directions for the next reserve (sec:directions). -/
lemma Stable.trimmed (h : Stable f K g S) :
    reserve K (2/5*error g S) ≤ (#(trim S (err g) (1/10)):ℝ) :=
  reserve_next h.kept h.bound (error_nn _ _) (trim_size h.nonempty (err_nn g))

/-- The first correction supplies a stable pair (sec:directions). -/
lemma Stable.start [CharP F 2] (q : Fintype.card F = 2^18) (h : (Par).E (err f) < 172/1000) :
    ∃ (K : ℝ) (g : FunctionOn F) (S : Finset F), Stable f K g S := by
  obtain ⟨T,s,n,i,k⟩ := first_move f q h
  refine ⟨#T,improve f s,T,by exact_mod_cast n,le_rfl,reserve_start (by positivity) k,?_⟩
  change err f s + 6*error (improve f s) T ≤ 1/2
  unfold Plane.cutoff at i
  linarith only [i,k]

#print axioms Stable.start
#print axioms Stable.trimmed
end MIPStar.GapFormal.ScalePrice.Correction
