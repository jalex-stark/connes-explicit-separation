import Connes.Phase3Wing.GraftTurn
import Connes.Phase3Wing.Center
import Connes.Phase3Wing.Layer

/-! A centered estimator for the two outcomes of a directly supplied bit. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Matrix AltPort Square Trit Clip Cross Prism
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d k w l : ℕ} {δ : ℝ} {T : Rect d k} {F G H J : M d} {B : M k}
  {Q : Clip.Bits w k} {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

theorem combine (p : Port T B F G δ) (q : Port T B H J δ)
    (n : 0 ≤ δ) (b : IsStarProjection B)
    (e : Square.Close (6*δ) ((F+G+(H+J))*T) T) :
    Copy T B (5/12*δ) := by
  have h := Balance.herm (p.pos.isSelfAdjoint.add q.pos.isSelfAdjoint).isHermitian
    (p.neg.isSelfAdjoint.add q.neg.isSelfAdjoint).isHermitian
  have z : Square.Close (6*δ) ((F+H+(G+J))*T) T := by
    rw [show F+H+(G+J) = F+G+(H+J) by abel]
    exact e
  have i := (Wire.at_zero p.on).add (Wire.at_zero q.on)
  have j := (Wire.at_zero p.off).add (Wire.at_zero q.off)
  rw [zero_add,← Matrix.add_mul,← Matrix.add_mul] at i j
  have m := Balance.center_bound b z (Wire.of_zero i) (Wire.of_zero j)
  exact ⟨_,matrixHalfProjection_isStarProjection _,(Balance.bisect h b m).mono (by linarith)⟩

theorem mirror (n : 0 ≤ δ) (h : Raw T Q X s δ) {y : Fin w} {p : Probe l}
    (e : tells s y p = true) : Copy T (yes (Q y)) (5/12*δ) := by
  cases p with
  | key i =>
    simp only [tells,beq_iff_eq] at e
    subst y
    have r := (h i).key.mono (show 3*δ ≤ 40*(5/12*δ) by linarith)
    rcases (show ∀ a : K, a = 0 ∨ a = 1 by decide) (s i).key.2 with b|b
    · rw [Clip.read,reply,b] at r
      exact ⟨_,active_proj _,r⟩
    · rw [Clip.read,reply,b] at r
      have t := Trit.compl r
      change Square.Close _ _ (T*(1-(1-yes (Q (s i).key.1)))) at t
      rw [sub_sub_cancel] at t
      exact ⟨_,(active_proj _).one_sub,t⟩
  | pair i j =>
    simp only [tells,Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨⟨x,a⟩,u,v⟩ := List.any_eq_true.mp e.1.2
    obtain ⟨⟨z,b⟩,r,t⟩ := List.any_eq_true.mp e.2
    change (x == y) = true at v
    change (z == y) = true at t
    rw [beq_iff_eq] at v t
    subst x
    subst z
    have p := tested_port a ((h i).tests _ u) (Clip.proj Q _) (yes_proj (Q y))
    have q := tested_port b ((h j).tests _ r) (Clip.proj Q _) (yes_proj (Q y))
    have c := (h j).key
    rw [e.1.1,Clip.read,reply,pick_other] at c
    change Square.Close _ _ (T*(1-Clip.read Q (s i).key)) at c
    have k := (h i).key.add c
    rw [← Matrix.add_mul,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one] at k
    apply Vein.combine p q n (yes_proj (Q y))
    rw [seen_sum,seen_sum]
    exact k.mono (by linarith)

#print axioms mirror
end
end MIPStar.Connes.Phase3Wing.Vein
