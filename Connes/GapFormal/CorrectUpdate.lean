import Connes.GapFormal.CorrectInvariant

/-! costdirections.tex. A simultaneous update of the point function and direction set. -/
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


variable {f g : FunctionOn F} {K : ℝ} {S : Finset F}

/-- Improve a stable pair while shrinking the remaining error by a factor of two fifths
(sec:directions). -/
theorem Stable.update [CharP F 2] (q : Fintype.card F = 2^18) (h : Stable f K g S) :
    ∃ (u : FunctionOn F) (T : Finset F), Stable f K u T ∧
      error u T ≤ 2/5*error g S := by
  let T := trim S (err g) (1/10)
  have c : 4456 ≤ (#T:ℝ) := (reserved h.initial (mul_nonneg (by norm_num)
    (error_nn _ _))).trans h.trimmed
  have n : T.Nonempty := card_pos.mp (by
    have k : 4456 ≤ #T := by exact_mod_cast c
    omega)
  have i : error g T ≤ error g S := trim_mean n
  have p : 0 ≤ Plane.cutoff-1/10 := by norm_num [Plane.cutoff]
  have b := next_rate c (contract g T q n p (fun j hj => by
    rw [sub_sub_cancel]; exact trim_le hj)) (after_nn g T)
  obtain ⟨s,_,w⟩ := choose_next g T n
  have r : error (improve g s) T ≤ 2/5*error g S := by
    linarith only [err_nn g s,w,b,i]
  refine ⟨improve g s,T,⟨h.initial,?_,?_,?_⟩,r⟩
  · have z : #T ≤ #S := card_le_card trim_sub
    exact le_trans (by exact_mod_cast z : (#T:ℝ) ≤ #S) h.bound
  · refine le_trans ?_ h.trimmed
    apply mul_le_mul_of_nonneg_left _ (by linarith only [h.initial])
    linarith only [r]
  · linarith only [moving f g s,h.moved,w,b,i,error_nn (improve g s) T]

#print axioms Stable.update
end MIPStar.GapFormal.ScalePrice.Correction
