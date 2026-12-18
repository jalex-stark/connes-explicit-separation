module

public import Connes.ShardRestore
public import Connes.DoubleSound

@[expose] public section
/-! SHARD §2. The selective comparisons have the same loss bound
as the full equality construction. -/
namespace MIPStar.Connes.Shard
open Square Crown
open Double (Roles Raw Reps Readout played lift_exists budget bits Delivered)
open Mux (Meter)
noncomputable section
variable {d k n m r b l t : ℕ} {T : Rect d k} {w : Roles} {δ : ℝ}
    {s : Sheet n m} {c : Weft.Play n m}

def trial (D : Delivered w (s.board c) T δ) (h : s.Valid w c) :
    Weft.Trial c T (160*δ) where
  P x :=
    let v := D.p (s.p.x x)
    ⟨v.P,v.ok.adj,v.ok.idem,v.ok.orth,v.ok.total⟩
  Q y := (D.q (s.p.y y)).obs id
  pos := mul_nonneg (by norm_num) D.pos
  test x y t a b z := by
    have u := Sheet.recover D h x y t a b z
    exact (mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ 32 by norm_num)).trans (by linarith)

theorem extract (v : Raw w (s.board c) T (tiny (Double.budget r b))) (ht : size T = 1)
    (z : Reps w) (a : s.Valid w c) (f : Weft.Forces c b) : Witness (tiny r) := by
  have h : 2^40 * tiny (Double.budget r b) ≤ tiny (r+(b+13)) := tiny_mul (by unfold Double.budget; omega)
  have q := h.trans (tiny_one _)
  obtain ⟨u⟩ := lift_exists v.magic ht (by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans q)
  let y := v.middle u
  obtain ⟨l⟩ := lift_exists (y.magic z) u.norm (by
    simp only [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans q)
  apply f (trial (y.inside z l) a) l.norm
  simp only [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans h

variable [NeZero l] [NeZero t]

theorem sound (z : Reps w) (a : s.Valid w c) (x : Readout l) (y : Readout t)
    (f : Weft.Forces c b) (h : ¬ Witness (tiny r)) :
    (played w (s.board c) x y).qValue ≤ 1 - tiny (bits r b) := by
  apply (played w (s.board c) x y).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : J → Meter (Fin l) d := fun x => ⟨P x,hp x⟩
  let Q' : J → Meter (Fin t) k := fun y => ⟨Q y,hq y⟩
  obtain ⟨v⟩ := Double.decode (T:=T) (P:=P') (Q:=Q') (r:=Double.budget r b) (w:=w)
    (c:=s.board c) (f:=x) (g:=y) S.corr_isProb (sub_le_comm.mp e.le) hr
  exact h (extract v ht z a f)

#print axioms sound
end
end MIPStar.Connes.Shard
