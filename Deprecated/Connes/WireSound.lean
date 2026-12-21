import Connes.WireSound
import Deprecated.Connes.WirePlay

/-! Declarations formerly in `Connes.WireSound` that no main theorem uses. -/

/-! WIRE §4. Take the adjoint after dilation to undo the interchange
of players. The proof only requires the choice of a second live matching. -/
namespace MIPStar.Connes.Wire

open Matrix Square AltPort Crown
noncomputable section

variable {n m d k w r b l : ℕ} {δ C : ℝ} {T : Rect d k} {c : Board n m} {s : Plan n w}

def bits (r b l : ℕ) := (r+(b+13)+10)*2+l

/-- Full finite-dimensional upper bound, allowing arbitrary pin identifications. -/
theorem sound (h : usable c = true) (hp : CanRead c C) (hc : C ≤ 2^b)
    (hw : (spec c s).pairs.length ≤ 2^l) (g : ¬ Witness (tiny r)) :
    (game c s).qValue ≤ 1 - tiny (bits r b l) := by
  apply (spec c s).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! t
  obtain ⟨a,k,T,ht,⟨p⟩⟩ := from_loss (a := r+(b+13)+10) S hw (sub_le_comm.mp t.le)
  obtain ⟨u,v,Z,e,⟨q⟩⟩ := simulation p ht h
  apply g (at_precision q hp hc e _)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (show (32:ℝ)*25 ≤ 2^10 by norm_num)
    (tiny_pos _).le).trans (tiny_mul (by omega))

end
end MIPStar.Connes.Wire
