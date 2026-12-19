import Connes.Phase3Small.Basis
import Connes.Phase3Small.WeightedDelivery

/-! Transport with squared losses on the outer square and actual
crossing multiplicities on the inner square. The payload forcing
estimate and the witness exclusion remain free parameters. -/
namespace MIPStar.Connes.Phase3Small.Weighted
open Square Crown
open Double (Readout Roles Test Plan)
open Shard (Sheet)
open Mux (Meter)
open Frame (played)
noncomputable section
variable {d k r b n m l t : ℕ} {T : Rect d k} {w : Frame} {c : Test}
    {v : Roles} {o : Weft.Play n m} {p : Plan n m} {s : Sheet n m}

def reserve : Tier → ℕ | .general => 24 | .seven => 23 | .eight => 23
def precision : Tier → ℕ | .general => 2 | .seven => 3 | .eight => 2
def scale : Tier → ℝ | .general => 3/2 | .seven => 17/16 | .eight => 3/2

variable (τ : Tier)
def budget (r b : ℕ) := r + (b+13) + reserve τ
def bits (r b : ℕ) := budget τ r b * 2 + precision τ
def amplitude (r b : ℕ) := scale τ * tiny (budget τ r b)

theorem positive (r b : ℕ) : 0 ≤ amplitude τ r b :=
  mul_nonneg (by cases τ <;> norm_num [scale]) (tiny_pos _).le

theorem enough (r b : ℕ) : 9 * tiny (bits τ r b) ≤ (amplitude τ r b)^2 := by
  unfold amplitude bits tiny
  rw [pow_add,pow_mul,mul_pow,mul_comm _ ((1/2:ℝ) ^ precision τ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by cases τ <;> norm_num [scale,precision]) (sq_nonneg _)

variable {τ}

theorem extract (v : Packet w (s.board o) T (amplitude τ r b))
    (e : energy v.rates ≤ 4 * amplitude τ r b ^ 2) (ht : size T = 1)
    (z : w.Centers) (h : Fits z τ) (a : Valid s w o) (f : Weft.Forces o b) :
    Witness (tiny r) := by
  have p : 2^(reserve τ) * tiny (budget τ r b) ≤ tiny (r+(b+13)) := tiny_mul le_rfl
  have q := p.trans (tiny_one _)
  obtain ⟨u⟩ := transfer_exists (v.gauge e) ht (by
    simp only [amplitude,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by cases τ <;> norm_num [scale,reserve])
      (tiny_pos _).le).trans q)
  let y := v.first e u
  obtain ⟨j⟩ := transfer_exists (y.gauge z h) u.norm (by
    simp only [amplitude,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (by cases τ <;> norm_num [scale,reserve,Tier.shift]) (tiny_pos _).le).trans q)
  apply f ((y.weighted z h j).trial a) j.norm
  simp only [amplitude,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (by cases τ <;> norm_num [scale,reserve,Tier.ratio]) (tiny_pos _).le).trans p

variable [NeZero l] [NeZero t]

theorem sound_frame (z : w.Centers) (u : Fits z τ) (a : Valid s w o)
    (x : Readout l) (y : Readout t) (f : Weft.Forces o b) (h : ¬ Witness (tiny r)) :
    (played w (s.board o) x y).qValue ≤ 1 - tiny (bits τ r b) := by
  apply (played w (s.board o) x y).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : J → Meter (Fin l) d := fun x => ⟨P x,hp x⟩
  let Q' : J → Meter (Fin t) k := fun y => ⟨Q y,hq y⟩
  obtain ⟨v,w⟩ := Account.capture (T:=T) (P:=P') (Q:=Q') (w:=w) (c:=s.board o)
    (f:=x) (g:=y) (positive τ r b) S.corr_isProb
    ((mul_le_mul_of_nonneg_left (sub_le_comm.mp e.le) (by norm_num)).trans (enough τ r b)) hr
  exact h (extract v w ht z u a f)

theorem sound (z : Basis w τ) (a : Valid s w o) (x : Readout l) (y : Readout t)
    (f : Weft.Forces o b) (h : ¬ Witness (tiny r)) :
    (played w (s.board o) x y).qValue ≤ 1 - tiny (bits τ r b) := by
  rw [← z.played]
  exact sound_frame z.centers z.fits (z.valid a) x y f h

theorem old (z : Basis (Original.frame v) τ) (a : p.Valid v o) (f : Weft.Forces o b) (h : ¬ Witness (tiny r))
    (win : (Double.game v p o l t).coValue = 1) :
    Duo.Result (Double.game v p o l t) l t (bits τ r b) := by
  apply Double.result win
  change (Double.game v p o l t).toGame.qValue ≤ _
  rw [← (Double.labels v p o l t).q_eq,← Original.played,← Original.board]
  exact sound z (Original.plan p a) _ _ f h

theorem shard (z : Basis (Original.frame v) τ) (a : s.Valid v o) (f : Weft.Forces o b) (h : ¬ Witness (tiny r))
    (win : (Shard.game v s o l t).coValue = 1) :
    Duo.Result (Shard.game v s o l t) l t (bits τ r b) := by
  apply Shard.result win
  change (Shard.game v s o l t).toGame.qValue ≤ _
  rw [← (Shard.labels v s o l t).q_eq,← Original.played]
  exact sound z (Original.valid a) _ _ f h

theorem code {e : Code l t} (z : Basis w τ) (a : Valid s w o)
    (f : Weft.Forces o b) (h : ¬ Witness (tiny r))
    (win : (Code.game w s e o).coValue = 1) :
    Duo.Result (Code.game w s e o) l t (bits τ r b) := by
  have q : (Code.game w s e o).qValue ≤ 1 - tiny (bits τ r b) := by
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
end MIPStar.Connes.Phase3Small.Weighted
