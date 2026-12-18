module

public import Connes.SquareQuantum

@[expose] public section
/-! RELATIVE §4. A common interface for sharper pre-cut bounds.
The amplitude exponent is independent of the matrix rigidity exponent. -/
namespace MIPStar.Connes.Square.Board

open Crown
noncomputable section
variable {n m w b t r : ℕ} {C : ℝ} {c : Board n m}

/-- Exponent from a witness threshold, propagation bound and question mass. -/
def lossBits (r b w : ℕ) := (r+(b+13))*2+w+10

theorem witness_trial {d k : ℕ} {T : Rect d k} (p : CanRead c C) (hc : C ≤ 2^b)
    (ht : size T = 1) (s : Trial c T (err t b)) : Witness (tiny ((t+11)*2)) := by
  apply s.witness p ht (err_small t b) (tiny_pos _).le
  have h := mul_le_mul_of_nonneg_right hc s.pos
  apply (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8192 by norm_num)).trans
  rw [← mul_assoc,show (8192:ℝ) = 2^13 by norm_num,← pow_add]
  unfold err
  apply tiny_mul
  omega

/-- Direct score bound using an even witness exponent. -/
theorem at_scale (hp : CanRead c C) (hc : C ≤ 2^b) (hw : c.samples.length ≤ 2^w)
    (g : ¬ Witness (tiny ((t+11)*2))) : c.game.qValue ≤ 1 - tiny (bits t b w) := by
  apply c.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,T,ht,⟨s⟩⟩ := trial_of_loss S hw (sub_le_comm.mp h.le)
  exact g (witness_trial hp hc ht s)

/-- Round the witness exponent up by one bit at most. -/
theorem at_threshold (hp : CanRead c C) (hc : C ≤ 2^b) (hw : c.samples.length ≤ 2^w)
    (hr : 22 ≤ r) (g : ¬ Witness (tiny r)) :
    c.game.qValue ≤ 1 - tiny (lossBits ((r+1)/2*2) b w) := by
  let t := (r+1)/2-11
  have he : (t+11)*2 = (r+1)/2*2 := by omega
  have l : ¬ Witness (tiny ((t+11)*2)) := by
    rintro ⟨d,k,T,u,v,hT,h,f⟩
    have e : tiny ((t+11)*2) ≤ tiny r := tiny_anti (by omega)
    exact g ⟨d,k,T,u,v,hT,fun i => (h i).trans e,fun i => (f i).trans e⟩
  have q := at_scale hp hc hw l
  rwa [bits,he] at q

#print axioms at_threshold

end
end MIPStar.Connes.Square.Board
