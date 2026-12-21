import Connes.Orbit.Gradient
import Deprecated.Connes.WordPush.Mix
import Deprecated.Connes.WordPush.Correct

/-! Declarations formerly in `Connes.Orbit.Gradient` that no main theorem uses. -/

/-!
# A common signed comparison for an entire word and a left unitary

The word correction v commutes with B. For each b in its unitary
group, b v still preserves the central projections of B. Moreover
testing b v followed by a central sign is a single test of v with
a changed left unitary. Thus the signed cost is uniform over both
the word and the choice of b.
-/
namespace MIPStar.Connes.Orbit

open Matrix Microstate ConnesALT ConnesRound Block AltPort Crown
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} {Y Z Z' : CMatrix d}
  {v w : UnitaryMatrix d} {δ r m : ℝ}

theorem gradient (Q : Resolution B) {F : Frame A} (W : Weights F) (c : Q.I → ℝ)
    (hc : ∀ z ∈ B, v.val * z = z * v.val) (h : Direct.Signed A B v r)
    (hb : w.val ∈ B) :
    let x := fun k => H W (c k)
    let y := pinch Q x
    ∑ k, q (x k * Q.p k) + q y ≤ 12*r^2 + 2*Block.ip y (act w (act v y)) := by
  let x := fun k => H W (c k)
  let y := pinch Q x
  have h' := joint Q F hc h w hb
  have he := pinch_energy Q h'.preserves x
  have hd : q (bracket (w*v).val y) = 2*q y - 2*Block.ip y (act w (act v y)) := by
    rw [sq_comm,disp,WordPush.square,act_norm,Crown.hs_sq,act_mul]
    change q y + q y - 2*Block.ip y (act w (act v y)) = _
    ring
  change q (bracket (w*v).val y) + _ ≤ _ + q y at he
  rw [hd] at he
  change (∑ k, q (x k * Q.p k)) + q y ≤ 12*r^2 + 2*Block.ip y (act w (act v y))
  linarith only [he,h'.gradient W c]

end
end MIPStar.Connes.Orbit
