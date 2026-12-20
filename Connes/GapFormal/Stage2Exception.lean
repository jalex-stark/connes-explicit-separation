import Connes.GapFormal.Stage2Tail

/-! sec:packed. Accept all answers if either address is overfull. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Second
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin Finset
open Signal (Draw)
open Incidence (Pairing Plane Design Label)
open Sampler (Plan)
open Tableau (Role Alice Bob AKey BKey countA countB)
open StagePlay (face Answer)
open Power (Address Site Projection Letters)
open scoped Classical Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {D E A B : Type} [Fintype D] [Fintype E] [Fintype A] [Fintype B]
    [Nonempty D] [Nonempty E] (G : Game D E A B) (l : D → Prop) (r : E → Prop)

/-- Pass immediately on an exception at either endpoint (sec:packed). -/
def allow : Game D E A B := { G with
  V x y u v := if l x ∧ r y then G.V x y u v else true }

/-- Accepted mass of one cell for a fixed answer distribution (sec:packed). -/
def accepts (P : Corr D E A B) (x : D) (y : E) :=
  ∑ i, ∑ j, if G.V x y i j then P x y i j else 0

omit [Nonempty D] [Nonempty E] [Fintype D] [Fintype E] in
/-- Acceptance with exceptions costs at most the two exceptional indicators (sec:packed). -/
lemma fee (P : Corr D E A B) (k : P.IsProb) (x : D) (y : E) :
    accepts (allow G l r) P x y ≤ accepts G P x y + excess (l x) + excess (r y) := by
  have h : 0 ≤ accepts G P x y :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split
      · exact k.nonneg x y i j
      · exact le_rfl
  by_cases a : l x <;> by_cases b : r y <;>
    simp only [accepts,allow,excess,a,b,and_true,and_false,if_false,if_true,k.sum_eq_one,
      add_zero,le_refl]
  all_goals unfold accepts at h; linarith only [h]

/-- Bound finite value after allowing exceptional questions on either side (sec:packed). -/
theorem cost_le (g : Power.Free G) {v : ℝ} (hv : 0 ≤ v)
    (h : G.qValue + (U D).E (fun x => excess (l x)) +
      (U E).E (fun y => excess (r y)) ≤ v) : (allow G l r).qValue ≤ v := by
  apply Game.qValue_le _ hv
  intro ι κ _ _ _ _ S
  refine le_trans ?_ (le_trans (add_le_add_left (add_le_add_left (G.le_qValue S) _) _) h)
  change avg G (accepts (allow G l r) S.corr) ≤ avg G (accepts G S.corr) + _ + _
  rw [g.avg,g.avg]
  refine le_trans ((U D).mono fun x => (U E).mono fun y => fee G l r S.corr S.corr_isProb x y) ?_
  simp only [Draw.add,Draw.const,le_refl]

#print axioms fee
#print axioms cost_le
end MIPStar.GapFormal.ScalePrice.Second
