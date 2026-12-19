import Connes.Phase3Wing.VeinPivot
import Connes.Phase3Wing.Micro

/-! The last shared projection is available on the right. Keep it
there when eliminating the two observations. Only a commutator on the
first corner needs its more expensive left approximation. -/
namespace MIPStar.Connes.Phase3Wing.Lace
open Matrix AltPort Square Trit Clip Cross
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768
variable {d k w : ℕ} {δ α : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {p q : Pin w} {X : Obs d} {B : M k}

theorem observed (b : IsStarProjection B) (h : Meet T X (Clip.read Q p) B (12/5*δ))
    (j : Meet T X (Clip.read Q p) (Clip.read Q q) (12/5*δ)) :
    Square.Close (1024*δ) (L (g.u q) (T+L (g.u p) T)) (R (sign b) (T+L (g.u p) T)) := by
  have z := Vein.restricted (g.left_proj p) (g.left_proj q) (Clip.proj Q p)
    (Clip.proj Q q) (g.agree p) (g.agree q) j
  have raw := (meet_slot h b).trans ((g.agree p).rproj b).symm
  have e := Cross.reverse (factor (factor raw))
    (Square.Close.refl (g.left p*T + g.left p*T))
  unfold Registers.u
  have w := z.trans e
  rw [Cross.combine,sign_R,Matrix.add_mul]
  rw [Cross.combine] at w
  exact w.mono (by linarith only [g.nonneg])

section
variable {s a u v : U d} {Z : U k}

theorem combine (h : Square.Close (1024*δ) (L v (T+L a T)) (R Z (T+L a T)))
    (j : Square.Close (1024*δ) (L u (T+L s T)) (R Z (T+L s T)))
    (c : Slide T α s a true) :
    Square.Close (3072*δ+α)
      (L v (T+L a T) + L s (L v (T+L a T)))
      (L u (T+L s T) + L a (R Z T - L s (R Z T))) := by
  have r := (show Square.Close α (L (s*a) T) (L (-(a*s)) T) from c).R Z
  rw [L_mul,L_neg,L_mul,R,R,Matrix.neg_mul,← inner_mat,← inner_mat,
    ← inner_mat,← inner_mat] at r
  have x := (h.add (h.L s))
  have y := (Square.Close.refl (R Z (T+L s T)+L a (R Z T))).add r
  rw [sub_L,sub_eq_add_neg,← add_assoc]
  have i := (j.symm.add (Square.Close.refl (L a (R Z T)))).add
    (Square.Close.refl (-L a (L s (R Z T))))
  have m : Square.Close (0+α)
      (R Z (T+L a T)+L s (R Z (T+L a T)))
      (R Z (T+L s T)+L a (R Z T) + -(L a (L s (R Z T)))) := by
    convert y using 1
    simp only [R,Matrix.add_mul,add_L,inner_mat]
    abel
  exact ((x.trans m).trans i).mono (by linarith only)

end

variable {F : Scene g} {x : I} {r : Pin w}

theorem residue (b : IsStarProjection B)
    (e : Copy T B (136800*δ))
    (h : Meet T X (Clip.read Q (F.atPin x 0)) B (12/5*δ)) :
    Square.Close (21889000*δ)
      (F.part x (R (sign b) T - L (F.axis x 0) (R (sign b) T))) 0 := by
  obtain ⟨P,z,cp⟩ := e
  have u := Clip.proj Q (F.atPin x 0)
  have t := factor (factor (Graft.near h u b z cp))
  have m := (g.mirrored (F.atPin x 0))
  have k : Square.Close (2*(2*(28*(12/5*δ)+40*(136800*δ))))
      (R (sign b) (R (sign u) T)) (R (sign u) (R (sign b) T)) := by
    rw [sign_R,sign_R,sign_R,sign_R,Square.Close]
    rw [Square.Close] at t
    convert t using 2
    simp only [Matrix.sub_mul,Matrix.add_mul]
    abel
  have s := ((Square.Close.R m (sign b)).trans k)
  rw [← LR] at s
  have a := F.restrict x s
  have fix : F.part x (R (sign u) (R (sign b) T)) = F.part x (R (sign b) T) := by
    rw [Scene.part,sign_R,Matrix.sub_mul,Matrix.add_mul,
      Matrix.mul_assoc _ _ (Clip.read Q (F.atPin x 0)),u.isIdempotentElem.eq,add_sub_cancel_right]
    rfl
  rw [fix] at a
  rw [Square.Close,sub_zero,Scene.part,Matrix.sub_mul,Matrix.sub_mul]
  exact (show Square.Close _ _ _ from a.symm).mono (by linarith only [g.nonneg])

end
end MIPStar.Connes.Phase3Wing.Lace
