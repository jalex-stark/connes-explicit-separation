module

public import Connes.SquareExtract
public import Connes.SquareGame
public import Connes.SquareScore
public import Connes.Dilate.Main

@[expose] public section
/-! LINEAR §2. Explicit upper bound on the finite tensor value in the
trusted model. The hypotheses separate table reading from rigidity. -/
namespace MIPStar.Connes.Square.Board

open Crown ThomGame.Analysis
noncomputable section
variable {n m w b t : ℕ} {C : ℝ} {c : Board n m}

/-- Drop the weight of a tested event, paying the total mass only once. -/
theorem one_event {p : Corr (Fin n) (Fin m) I I} (hp : p.IsProb)
    (x : Fin n) (y : Fin m) (u : y ∈ c.choices x) (a b : I)
    (h : c.check x y a b = false) :
    p x y a b ≤ c.played.total * (1-c.played.winProb p) := by
  have bad : c.played.V x y a b = false := by
    rw [Bool.eq_false_iff]
    intro e
    have k := ((c.win_iff x y a b).mp e).2
    rw [h] at k
    contradiction
  have l := event_le c.total_pos.ne' hp x y a b bad
  rw [Game.μ, div_mul_eq_mul_div, div_le_iff₀ c.total_pos,mul_comm _ c.played.total] at l
  exact (le_mul_of_one_le_left (hp.nonneg _ _ _ _) (c.unit_le x y u)).trans l

/-- The score exponent. There are w bits of total question weight,
ten bits for the sign comparison and b bits of propagation cost. -/
def bits (t b w : ℕ) := ((t+11)*2+(b+13))*2+w+10

theorem amplitude {x : ℝ} (hx : 0 ≤ x) (h : x^2 ≤ 2^w * tiny (bits t b w)) :
    32*x ≤ err t b := by
  apply (sq_le_sq₀ (by positivity) (tiny_pos _).le).mp
  rw [mul_pow, tiny_pow]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  rw [← mul_assoc, show (32:ℝ)^2 = 2^10 by norm_num,← pow_add]
  apply tiny_mul
  unfold bits
  omega

/-- From an arbitrary pair of POVMs to the trial with small losing amplitudes. -/
theorem trial_of_loss {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QStrategy (Fin n) (Fin m) I I ι κ) (hw : c.samples.length ≤ 2^w)
    (h : 1-c.played.winProb S.corr ≤ tiny (bits t b w)) :
    ∃ (d k : ℕ) (T : Rect d k), size T = 1 ∧ Nonempty (Trial c T (err t b)) := by
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,r⟩ := Dilate.rectangular S
  refine ⟨d,k,T,ht,⟨⟨fun x => ⟨P x,hp x⟩, fun y => ⟨Q y,hq y⟩, (tiny_pos _).le,?_⟩⟩⟩
  intro x y e a b' g
  apply amplitude (rectHSNorm_nonneg _ _)
  apply (r x y a b').le.trans
  apply (one_event S.corr_isProb x y e a b' g).trans
  refine mul_le_mul ?_ h (sub_nonneg.mpr (c.played.winProb_le_one S.corr_isProb))
    (by positivity)
  rw [total]
  exact_mod_cast hw

/-- The value bound includes supremal, potentially unattained strategies. -/
theorem q_bound (hp : CanRead c C) (hc : C ≤ 2^b) (hw : c.samples.length ≤ 2^w)
    (g : Rigidity (tiny t)) : c.game.qValue ≤ 1 - tiny (bits t b w) := by
  apply c.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,T,ht,⟨s⟩⟩ := trial_of_loss S hw (sub_le_comm.mp h.le)
  exact no_trial hp hc g ht s

#print axioms one_event
#print axioms trial_of_loss
#print axioms q_bound

end
end MIPStar.Connes.Square.Board
