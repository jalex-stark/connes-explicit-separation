import Deprecated.Connes.Phase3Small.ExactLoss
import Connes.Phase3Small.Restore

/-! From the original and compressed three-question rules to the old
payload trial, using all the whole sign transfers and the exact factor
for the nine question pairs. -/
namespace MIPStar.Connes.Phase3Small.Sharp
open Square Crown
open Double (Readout Roles Test Reps Plan)
open Shard (Sheet)
open Mux (Meter)
open Frame (played)
noncomputable section
variable {d k r b n m l t : ℕ} {T : Rect d k} {w : Frame} {c : Test}
    {v : Roles} {o : Weft.Play n m} {p : Plan n m} {s : Sheet n m}

def budget (r b : ℕ) := r + (b+38)
def bits (r b : ℕ) := budget r b * 2 + 2

theorem extract (v : Packet w (s.board o) T (err (budget r b))) (ht : size T = 1)
    (z : w.Centers) (a : Valid s w o) (f : Weft.Forces o b) : Witness (tiny r) := by
  have h : 2^25 * tiny (budget r b) ≤ tiny (r+(b+13)) := tiny_mul (by unfold budget; omega)
  have q := h.trans (tiny_one _)
  obtain ⟨u⟩ := fast_exists v.square ht (by
    simp only [err,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans q)
  let y := v.align u
  obtain ⟨j⟩ := fast_exists (y.square z) u.norm (by
    simp only [err,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans q)
  apply f ((y.rich z j).trial a) j.norm
  simp only [err,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans h

variable [NeZero l] [NeZero t]

theorem sound (z : w.Centers) (a : Valid s w o) (x : Readout l) (y : Readout t)
    (f : Weft.Forces o b) (h : ¬ Witness (tiny r)) :
    (played w (s.board o) x y).qValue ≤ 1 - tiny (bits r b) := by
  apply (played w (s.board o) x y).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : J → Meter (Fin l) d := fun x => ⟨P x,hp x⟩
  let Q' : J → Meter (Fin t) k := fun y => ⟨Q y,hq y⟩
  obtain ⟨v⟩ := capture (T:=T) (P:=P') (Q:=Q') (r:=budget r b) (w:=w)
    (c:=s.board o) (f:=x) (g:=y) S.corr_isProb (sub_le_comm.mp e.le) hr
  exact h (extract v ht z a f)

theorem old (z : Reps v) (a : p.Valid v o) (f : Weft.Forces o b) (h : ¬ Witness (tiny r))
    (win : (Double.game v p o l t).coValue = 1) :
    Duo.Result (Double.game v p o l t) l t (bits r b) := by
  apply Double.result win
  change (Double.game v p o l t).toGame.qValue ≤ _
  rw [← (Double.labels v p o l t).q_eq,← Original.played,← Original.board]
  exact sound (Original.centers z) (Original.plan p a) _ _ f h

theorem shard (z : Reps v) (a : s.Valid v o) (f : Weft.Forces o b) (h : ¬ Witness (tiny r))
    (win : (Shard.game v s o l t).coValue = 1) :
    Duo.Result (Shard.game v s o l t) l t (bits r b) := by
  apply Shard.result win
  change (Shard.game v s o l t).toGame.qValue ≤ _
  rw [← (Shard.labels v s o l t).q_eq,← Original.played]
  exact sound (Original.centers z) (Original.valid a) _ _ f h

theorem code {e : Code l t} (z : w.Centers) (a : Valid s w o)
    (f : Weft.Forces o b) (h : ¬ Witness (tiny r))
    (win : (Code.game w s e o).coValue = 1) :
    Duo.Result (Code.game w s e o) l t (bits r b) := by
  have q : (Code.game w s e o).qValue ≤ 1 - tiny (bits r b) := by
    change (Code.game w s e o).toGame.qValue ≤ _
    rw [← (Code.labels w s e o).q_eq]
    exact sound z a _ _ f h
  refine ⟨?_,rfl,rfl,rfl,rfl,Code.count w s e o,win,q,q.trans_lt
    (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans win)
  · intro D hd g
    obtain ⟨x,y,_⟩ := Binary.necessary D hd g
    exact ⟨x,y⟩

#print axioms extract
#print axioms sound
#print axioms old
#print axioms shard
#print axioms code
end
end MIPStar.Connes.Phase3Small.Sharp
