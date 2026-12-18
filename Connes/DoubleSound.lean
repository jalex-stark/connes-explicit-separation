module

public import Connes.DoubleRestore
public import Connes.DuoNaimark

@[expose] public section
/-! DOUBLE §3. Forty additional bits above the old trial tolerance
suffice. This estimate holds for arbitrary readouts on each side. -/
namespace MIPStar.Connes.Double
open Square Crown
open Mux (Meter)
noncomputable section
variable {d k n m r b l t : ℕ} {T : Rect d k} {w : Roles}
    {p : Plan n m} {c : Weft.Play n m}

def budget (r b : ℕ) := r+(b+53)
def bits (r b : ℕ) := (budget r b)*2+4

theorem extract (s : Raw w (p.board c) T (tiny (budget r b))) (ht : size T = 1)
    (z : Reps w) (a : p.Valid w c) (f : Weft.Forces c b) : Witness (tiny r) := by
  have h : 2^40 * tiny (budget r b) ≤ tiny (r+(b+13)) := tiny_mul (by unfold budget; omega)
  have q := h.trans (tiny_one _)
  obtain ⟨v⟩ := lift_exists s.magic ht (by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans q)
  let y := s.middle v
  obtain ⟨l⟩ := lift_exists (y.magic z) v.norm (by
    simp only [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans q)
  apply f ((y.inside z l).trial a) l.norm
  simp only [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans h

variable [NeZero l] [NeZero t]

theorem sound (z : Reps w) (a : p.Valid w c) (x : Readout l) (y : Readout t)
    (f : Weft.Forces c b) (h : ¬ Witness (tiny r)) :
    (played w (p.board c) x y).qValue ≤ 1 - tiny (bits r b) := by
  apply (played w (p.board c) x y).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : J → Meter (Fin l) d := fun x => ⟨P x,hp x⟩
  let Q' : J → Meter (Fin t) k := fun y => ⟨Q y,hq y⟩
  obtain ⟨s⟩ := decode (T:=T) (P:=P') (Q:=Q') (r:=budget r b) (w:=w)
    (c:=p.board c) (f:=x) (g:=y) S.corr_isProb (sub_le_comm.mp e.le) hr
  exact h (extract s ht z a f)

#print axioms sound
end
end MIPStar.Connes.Double
