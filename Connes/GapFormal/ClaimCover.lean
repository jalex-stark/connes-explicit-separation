import Connes.GapFormal.FullEvents

/-! Dinur/paper/costdirect.tex, full transcript on the same vector.
Taking all wrong-to-correct transitions in the upper bound suffices
because the proof never changes that vector simultaneously at all stages. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

variable {L G F : Type} {n : ℕ} [DecidableEq F] (ok : G → Bool)
  (w : Fin (n+1) → L → F) (y : Fin (n+1) → G → F)

/-- Correction of a wrong incoming claim at a particular stage (sec:direct). -/
def correction (j : Fin n) := fixes ok (w j.castSucc) (w j.succ) (y j.castSucc) (y j.succ)

/-- Every incorrect claim either remains wrong at the end or is followed by a correction
(sec:direct). -/
lemma covers (l : L) (u : G) (i : Fin (n+1)) (h : fails ok (w i) (y i) l u) :
    fails ok (w (Fin.last n)) (y (Fin.last n)) l u ∨ ∃ j, correction ok w y j l u := by
  induction i using Fin.reverseInduction with
  | last => exact Or.inl h
  | cast i ih =>
    by_cases e : y i.succ u = w i.succ l
    · exact Or.inr ⟨i,by simp only [correction,fixes,h,e,decide_true,Bool.and_self]⟩
    · exact ih (by simp [fails,e,(Bool.and_eq_true _ _ |>.mp h).1])

/-- Bound the weighted error indicator by the last error and all correction indicators
(sec:direct). -/
lemma cover_weight (l : L) (u : G) (i : Fin (n+1)) {m : ℝ} (hm : 0 ≤ m) :
    (if fails ok (w i) (y i) l u then m else 0) ≤
      (if fails ok (w (Fin.last n)) (y (Fin.last n)) l u then m else 0)+
      ∑ j, if correction ok w y j l u then m else 0 := by
  have nn (a : Bool) : 0 ≤ if a then m else 0 := by split <;> first | exact hm | exact le_rfl
  have hp := sum_nonneg (s:=univ) fun j _ => nn (correction ok w y j l u)
  split
  · rename_i h
    rcases covers ok w y l u i h with he | ⟨j,hj⟩
    · rw [if_pos he]
      exact le_add_of_nonneg_right hp
    · have hs := single_le_sum (f:=fun j => if correction ok w y j l u then m else 0)
        (fun k _ => nn _) (mem_univ j)
      simp only [if_pos hj] at hs
      exact hs.trans (le_add_of_nonneg_left (nn _))
  · exact add_nonneg (nn _) hp

variable [Fintype L] [Fintype G] [DecidableEq ι] [DecidableEq κ]
  (D : Projectors L κ) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Cover every incorrect claim on success, even when the vector depends on the full challenge
and the hash (sec:direct). -/
theorem cover (i : Fin (n+1)) :
    mass D K Y (fails ok (w i) (y i)) ≤
      mass D K Y (fails ok (w (Fin.last n)) (y (Fin.last n)))+
        ∑ j, mass D K Y (correction ok w y j) := by
  unfold mass
  rw [sum_comm (f:=fun j l => ∑ u,
    if correction ok w y j l u then sqF (D.E l*Y*K.E u) else 0),← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [sum_comm (f:=fun j u => if correction ok w y j l u then
    sqF (D.E l*Y*K.E u) else 0),← sum_add_distrib]
  exact sum_le_sum fun u _ => cover_weight ok w y l u i (sqF_nn _)

#print axioms covers
#print axioms cover
end MIPStar.GapFormal.HS
