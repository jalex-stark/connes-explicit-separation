import Connes.Phase3Small.SweepTurn

namespace MIPStar.Connes.Phase3Small.Sweep
open Square Matrix AltPort
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ} {A B : M k}
    (p q : Meter Bool d) (w : Meter Bool k)

theorem corner
    (f : Square.Close a (p.P true*T) (T*A))
    (g : Square.Close c (q.P true*(T*A)) (T*A*w.P true)) :
    size (p.P false*q.P true*p.P true*T) ≤ a+c := by
  have t := (bit_le q w (p.P true*T-T*A) true).trans f
  have l : Square.Close a (q.P true*(p.P true*T)-p.P true*T*w.P true)
      (q.P true*(T*A)-T*A*w.P true) := by
    rw [Square.Close,sub_sub_sub_comm,← Matrix.mul_sub,← Matrix.sub_mul]
    exact t
  have m : Square.Close c (q.P true*(T*A)-T*A*w.P true) 0 := by
    rw [Square.Close,sub_zero]
    exact g
  have z := (l.trans m).lproj (p.proj false)
  rw [Square.Close,Matrix.mul_zero,sub_zero,Matrix.mul_sub,
     ← Matrix.mul_assoc (p.P false) _ (w.P true),← Matrix.mul_assoc (p.P false) _ T,
     p.ok.orth false true (by decide),Matrix.zero_mul,Matrix.zero_mul,sub_zero] at z
  simpa only [Matrix.mul_assoc] using z

theorem split :
    size (q.P true*p.P true*T-p.P true*q.P true*T)^2 =
      size (p.P false*q.P true*p.P true*T)^2 + size (p.P true*q.P true*p.P false*T)^2 := by
  have eq : q.P true*p.P true*T-p.P true*q.P true*T =
      p.P false*q.P true*p.P true*T-p.P true*q.P true*p.P false*T := by
    have z : p.P false = 1 - p.P true := Phase3Gap.complement p true
    simp only [z,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one]
    abel
  have ortho :
      (p.P false*q.P true*p.P true*T)ᴴ * (p.P true*q.P true*p.P false*T) = 0 := by
    simp only [conjTranspose_mul,p.ok.adj,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (p.P false) (p.P true),p.ok.orth false true (by decide)]
    simp
  rw [eq,size,rectHSNorm_sub_sq,ortho,matrixTraceReal_gram,matrixTraceReal_gram]
  simp [size,matrixTraceReal]

theorem turn (u : IsStarProjection A) (v : IsStarProjection B)
    (f : Square.Close a (p.P true*T) (T*A)) (g : Square.Close b (q.P true*T) (T*B))
    (h : Square.Close c (q.P true*(T*A)) (T*A*w.P true)) :
    size (q.P true*p.P true*T-p.P true*q.P true*T)^2 ≤ (a+c)^2+(a+c+a+b)^2 := by
  have l := corner p q w f h
  rw [split]
  exact add_le_add (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) l 2)
    (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (reverse p q u v f g l) 2)

#print axioms corner
#print axioms split
#print axioms turn
end
end MIPStar.Connes.Phase3Small.Sweep
