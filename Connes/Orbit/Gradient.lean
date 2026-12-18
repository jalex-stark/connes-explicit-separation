module

public import Connes.WordPush.Mix
public import Connes.WordPush.Correct
public import Connes.Block.Twirl

@[expose] public section
/-!
# A common signed comparison for an entire word and a left unitary

The word correction v commutes with B. For each b in its unitary
group, b v still preserves the central projections of B. Moreover
testing b v followed by a central sign is a single test of v with
a changed left unitary. Thus the signed cost is uniform over both
the word and the choice of b.
-/
namespace MIPStar.Connes.Orbit

open Matrix Microstate ConnesALT ConnesRound Block ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} {Y Z Z' : CMatrix d}
  {v w : UnitaryMatrix d} {δ r m : ℝ}

theorem joint (Q : Resolution B) (F : Frame A)
    (hc : ∀ z ∈ B, v.val * z = z * v.val) (h : Direct.Signed A B v r)
    (b : UnitaryMatrix d) (hb : b.val ∈ B) :
    SignedBound Q F (b*v).val r := by
  refine ⟨⟨(b*v).prop,?_⟩,fun s => F.D_le ?_⟩
  · intro k
    change b.val*v.val*Q.p k = Q.p k*(b.val*v.val)
    rw [Matrix.mul_assoc,hc _ (Q.mem k),← Matrix.mul_assoc,← Q.comm k hb,Matrix.mul_assoc]
  intro x hx
  have hu := signed_unit Q s
  obtain ⟨z,hz,hq⟩ := h (b*⟨_,hu.2⟩) (B.mul_mem hb hu.1) ⟨x,hx.2⟩ hx.1
  refine (err_best hz _ _).trans ?_
  change q (conjBy (b.val*v.val*signed Q s) x-z) ≤ _
  rw [Matrix.mul_assoc,hc _ hu.1,← Matrix.mul_assoc,conjBy_comp]
  exact hq

theorem slope (Y : CMatrix d) (b : UnitaryMatrix d) (hz : hsNorm (Z-Z') ≤ δ) :
    Block.ip Y (act b Z) - Block.ip Y (act b Z') ≤ hsNorm Y * δ := by
  rw [← ip_sub,← map_sub]
  refine (dot_cs _ _).trans (mul_le_mul_of_nonneg_left ?_ (hsNorm_nonneg _))
  rw [act_norm]
  exact hz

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
