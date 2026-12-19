import Connes.Phase3Wing.LaceReflect
import Connes.Phase3Wing.Align

/-! Transport a sign across the parity of two signs by keeping the
two observed branches separate. Only the less accurate branch pays
for recovering the parity. -/
namespace MIPStar.Connes.Phase3Wing.Lace
open Foil Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {A B C S : M k} {P H : M d}
  {Q : Clip.Bits w k} {i j : Fin w} {δ α : ℝ}
set_option maxHeartbeats 2400000

theorem opposite (s : IsStarProjection S) (b : IsStarProjection B)
    (h : Square.Close α (T*weight (S+B)) T) :
    Square.Close α (T*weight (S+(1-B))) T := by
  rw [Square.Close,weight_split s b] at h
  rw [Square.Close,weight_split s b.one_sub,← size_neg]
  convert h using 2
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_one]
  abel

theorem make_arc (h : Square.Close α (T*weight (Clip.read Q (i,0)+Clip.read Q (j,0))) T) :
    Foil.Arc T Q i j α := by
  have u := Clip.proj Q (i,0)
  have v := Clip.proj Q (j,0)
  have x := opposite v u (show Square.Close α (T*weight (Clip.read Q (j,0)+Clip.read Q (i,0))) T
    by rwa [add_comm])
  rw [add_comm] at x
  intro a b
  fin_cases a <;> fin_cases b
  · exact h
  · exact opposite u v h
  · exact x
  · exact opposite u.one_sub v x

theorem tip (s : IsStarProjection S) (b : IsStarProjection B)
    (h : Square.Close α (R (sign s) (T*B)) (R (sign s) T * (1-B))) :
    Square.Close α (T*weight (S+B)) T := by
  rw [Square.Close,sign_R,sign_R] at h
  rw [Square.Close,weight_split s b,← size_neg]
  convert h using 2
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_one,
    Matrix.mul_assoc]
  abel

theorem chain (s : IsStarProjection S) (a : IsStarProjection A) (b : IsStarProjection B)
    (c : IsStarProjection C) (p : IsStarProjection P) (u : IsStarProjection H)
    (m : Square.Close (3*δ) (P*T) (T*A)) (n : Square.Close (3*δ) (H*T) (T*S))
    (e : Near T A S (644*δ))
    (h : Square.Close (260000*δ) (T*weight (S+B)) T)
    (f : Square.Close (10*δ) (T*A*B) (T*A*C))
    (g : Square.Close (6250000*δ) (T*(1-A)*B) (T*(1-A)*(1-C))) :
    Square.Close (14000000*δ) (T*weight (S+C)) T := by
  have z := (rectHSNorm_nonneg _ _).trans n
  have q := dual u s n
  have o := (prepend p b b.one_sub m (anti_R s b h)).trans
    (((still_R s e).trans (Square.Close.rproj q a).symm).rproj b.one_sub)
  have t := (prepend p.one_sub b.one_sub b (Trit.compl m)
    (by have v := anti_R s b.one_sub (opposite s b h); rwa [sub_sub_cancel] at v)).trans
    (((still_R s e.other).trans (Square.Close.rproj q a.one_sub).symm).rproj b)
  have f' := complementary f
  have g' := complementary g
  rw [sub_sub_cancel] at g'
  have x := f.add g'
  have y := f'.add g
  rw [← Matrix.add_mul _ _ C,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one] at x
  rw [← Matrix.add_mul _ _ (1-C),← Matrix.mul_add,add_sub_cancel,Matrix.mul_one] at y
  have r := (x.symm.R (sign s))
  rw [R,R,Matrix.add_mul] at r
  have j := y.L (sign u)
  simp only [add_L,inner_mat] at j
  apply tip s c
  exact (((r.trans (o.add t)).trans j).trans (Square.Close.rproj q c.one_sub)).mono
    (by linarith only [z])

#print axioms make_arc
#print axioms chain
end
end MIPStar.Connes.Phase3Wing.Lace
