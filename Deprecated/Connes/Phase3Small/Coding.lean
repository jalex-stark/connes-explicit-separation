import Connes.Phase3Small.Coding
import Deprecated.Connes.Phase3Small.Sound

/-! Declarations formerly in `Connes.Phase3Small.Coding` that no main theorem uses. -/

/-! A code can use any alphabet and any padding. The round trip must
preserve the outer digit, the designated inner class and the relevant
payload symbol on occupied slots. The commuting proof uses only these
local requirements. -/
namespace MIPStar.Connes.Phase3Small
open Square Amplify Crown
open Double (Readout Reply Good bits)
open Shard (Sheet)
open Frame (check played total)
variable {n m l t : ℕ} (w : Frame) (s : Sheet n m)

namespace Code
variable (e : Code l t) (c : Weft.Play n m)

variable {w s e c}

/-- The quantitative game statement including both minimum question counts. -/
theorem close [NeZero l] [NeZero t] {r b : ℕ} (z : w.Centers) (a : Valid s w c)
    (f : Weft.Forces c b) (h : ¬ Witness (tiny r)) (win : (game w s e c).coValue = 1) :
    Duo.Result (game w s e c) l t (bits r b) := by
  have q : (game w s e c).qValue ≤ 1 - tiny (bits r b) := by
    change (game w s e c).toGame.qValue ≤ _
    rw [← (labels w s e c).q_eq]
    exact sound z a _ _ f h
  refine ⟨?_,rfl,rfl,rfl,rfl,count w s e c,win,q,q.trans_lt
    (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans win)
  · intro D hd g
    obtain ⟨x,y,_⟩ := Binary.necessary D hd g
    exact ⟨x,y⟩

#print axioms close
end Code
end MIPStar.Connes.Phase3Small
