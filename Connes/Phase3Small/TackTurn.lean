import Connes.Phase3Small.Tack

namespace MIPStar.Connes.Phase3Small.Tack
open Square Matrix Weft AltPort
open Tide (slim slim_proj)
open Win (sign)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ}
    (A P : Obs d) (Q R : Obs k)
set_option maxHeartbeats 1200000

theorem turn (hδ : 0 ≤ δ)
    (f : Square.Close (11200*δ) (part A 1 true*T) (T*part Q 0 false))
    (g : Square.Close (9900*δ) (part P 1 true*T) (T*part R 1 true))
    (h : Square.Close (13000*δ) (part P 1 true*(T*part Q 0 false)) (T*part Q 0 false*part Q 1 true)) :
    size (T*part Q 0 false*part R 1 true-T*part R 1 true*part Q 0 false) ≤ 65000*δ := by
  let x := Loft.select Q 0 false
  let y := slim R 1
  let u := slim A 1
  let v := slim P 1
  have a : Square.Close (11200*δ) (x.P true*Tᴴ) (Tᴴ*u.P true) := by
    simp only [x,u,Loft.selected,slim_proj]
    exact Clip.adjoint f (part_proj _ _ _) (part_proj _ _ _)
  have b : Square.Close (9900*δ) (y.P true*Tᴴ) (Tᴴ*v.P true) := by
    simp only [y,v,slim_proj]
    exact Clip.adjoint g (part_proj _ _ _) (part_proj _ _ _)
  have c := Clip.adjoint h (part_proj _ _ _) (part_proj _ _ _)
  rw [conjTranspose_mul,(part_proj _ _ _).isSelfAdjoint.isHermitian.eq] at c
  have t := Fern.comm_bound x y (part_proj Q 1 true) (v.proj true)
    (Dock.shift x u a) b (by simpa only [x,v,Loft.selected,slim_proj] using c)
  have z : size (y.P true*x.P true*Tᴴ-x.P true*y.P true*Tᴴ) ≤ 65000*δ :=
    (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
      (t.trans (by linarith only [sq_nonneg δ]))
  rw [← Sweep.adj,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    x.ok.adj,y.ok.adj,← Matrix.mul_assoc,← Matrix.mul_assoc] at z
  simpa only [x,y,Loft.selected,slim_proj] using z

theorem yes {X : Rect d k} {p : M d} {B : M k} {a : ℝ}
    (v : Square.Close a (p*X) (X*B)) : Square.Close a ((1-p)*X) (X*(1-B)) := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Square.Close,sub_sub_sub_cancel_left]
  exact v.symm

theorem signal (hδ : 0 ≤ δ)
    (f : Square.Close (11200*δ) (part A 1 true*T) (T*part Q 0 false))
    (g : Square.Close (9900*δ) (part P 1 true*T) (T*part R 1 true))
    (h : Square.Close (13000*δ) (part P 1 true*(T*part Q 0 false)) (T*part Q 0 false*part Q 1 true))
    (b : I) :
    size (part P 1 (!(sign b 1))*T*read Q R b) ≤ 75000*δ := by
  have t := turn A P Q R hδ f g h
  have l (z : Bool) :
      Square.Close (75000*δ) (part P 1 true*(T*part Q 0 z))
        (T*part Q 0 z*part (choose Q R z) 1 true) := by
    cases z
    · exact h.mono (by linarith)
    · have y := g.rproj (part_proj Q 0 true)
      rw [Matrix.mul_assoc (part P 1 true)] at y
      have z : Square.Close (65000*δ) (T*part R 1 true*part Q 0 true)
          (T*part Q 0 true*part R 1 true) := by
        rw [Square.Close,show part Q 0 true = 1-part Q 0 false by
           rw [Phase3Weft.complement,sub_sub_cancel]]
        rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub T,Matrix.mul_one,Matrix.sub_mul,
          sub_sub_sub_cancel_left]
        exact t
      exact (y.trans z).mono (by linarith)
  let S := choose Q R (sign b 0)
  have y (x : Bool) : Square.Close (75000*δ) (part P 1 x*(T*part Q 0 (sign b 0)))
      (T*part Q 0 (sign b 0)*part S 1 x) := by
    cases x
    · rw [Phase3Weft.complement,Phase3Weft.complement]
      exact yes (l (sign b 0))
    · exact l _
  have z := (y (!(sign b 1))).rproj (part_proj S 1 (sign b 1))
  rw [Matrix.mul_assoc (T*part Q 0 _),← slim_proj S,← slim_proj S,
    (slim S 1).ok.orth _ _ (by cases sign b 1 <;> decide),Matrix.mul_zero,
    Square.Close,sub_zero] at z
  simpa only [S,read,slim_proj,Matrix.mul_assoc] using z

#print axioms turn
#print axioms signal
end
end MIPStar.Connes.Phase3Small.Tack
