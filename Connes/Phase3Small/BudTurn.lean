import Connes.Phase3Small.SprigCheck

namespace MIPStar.Connes.Phase3Small.Bud
open Sprig (read choose)
open Square Matrix Weft AltPort
open Tide (slim slim_proj)
open Win (sign)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ}
    (A P : Obs d) (Q R : Obs k) (i j : J) (m ℓ : Bool)
set_option maxHeartbeats 1200000

theorem turn (hδ : 0 ≤ δ)
    (f : Square.Close (13000*δ) (part A i m*T) (T*part Q 0 ℓ))
    (g : Square.Close (22000*δ) (part P j true*T) (T*part R 1 true))
    (h : Square.Close (24000*δ) (part P j true*(T*part Q 0 ℓ)) (T*part Q 0 ℓ*part Q 1 true)) :
    size (T*part Q 0 ℓ*part R 1 true-T*part R 1 true*part Q 0 ℓ) ≤ 112000*δ := by
  let x := Loft.select Q 0 ℓ
  let y := slim R 1
  let u := Loft.select A i m
  let v := slim P j
  have a : Square.Close (13000*δ) (x.P true*Tᴴ) (Tᴴ*u.P true) := by
    simp only [x,u,Loft.selected]
    exact Clip.adjoint f (part_proj _ _ _) (part_proj _ _ _)
  have b : Square.Close (22000*δ) (y.P true*Tᴴ) (Tᴴ*v.P true) := by
    simp only [y,v,slim_proj]
    exact Clip.adjoint g (part_proj _ _ _) (part_proj _ _ _)
  have c := Clip.adjoint h (part_proj _ _ _) (part_proj _ _ _)
  rw [conjTranspose_mul,(part_proj _ _ _).isSelfAdjoint.isHermitian.eq] at c
  have t := Fern.comm_bound x y (part_proj Q 1 true) (v.proj true)
    (Dock.shift x u a) b (by simpa only [x,v,Loft.selected,slim_proj] using c)
  have z : size (y.P true*x.P true*Tᴴ-x.P true*y.P true*Tᴴ) ≤ 112000*δ :=
    (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
      (t.trans (by linarith only [sq_nonneg δ]))
  rw [← Sweep.adj,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    x.ok.adj,y.ok.adj,← Matrix.mul_assoc,← Matrix.mul_assoc] at z
  simpa only [x,y,Loft.selected,slim_proj] using z

def rate (ℓ z : Bool) : ℝ := if z=ℓ then 24000 else 134000

theorem rate_pos (ℓ z : Bool) : 0 ≤ rate ℓ z := by unfold rate; split <;> norm_num

theorem signal (hδ : 0 ≤ δ)
    (f : Square.Close (13000*δ) (part A i m*T) (T*part Q 0 ℓ))
    (g : Square.Close (22000*δ) (part P j true*T) (T*part R 1 true))
    (h : Square.Close (24000*δ) (part P j true*(T*part Q 0 ℓ)) (T*part Q 0 ℓ*part Q 1 true))
    (b : I) :
    size (part P j (!(sign b 1))*T*Sprig.read Q R ℓ b) ≤ rate ℓ (sign b 0)*δ := by
  have t := turn A P Q R i j m ℓ hδ f g h
  have l (z : Bool) :
      Square.Close (rate ℓ z*δ) (part P j true*(T*part Q 0 z))
        (T*part Q 0 z*part (choose Q R ℓ z) 1 true) := by
    by_cases e : z=ℓ
    · subst z; simpa only [rate,choose,if_true] using h
    · simp only [rate,choose,if_neg e]
      have y := g.rproj (part_proj Q 0 z)
      rw [Matrix.mul_assoc (part P j true)] at y
      have zs : Square.Close (112000*δ) (T*part R 1 true*part Q 0 z)
          (T*part Q 0 z*part R 1 true) := by
        rw [Square.Close,show part Q 0 z = 1-part Q 0 ℓ by
           cases z <;> cases ℓ <;> first | contradiction | simp only [Phase3Weft.complement,sub_sub_cancel]]
        rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub T,Matrix.mul_one,Matrix.sub_mul,
          sub_sub_sub_cancel_left]
        exact t
      exact (y.trans zs).mono (by linarith)
  let S := choose Q R ℓ (sign b 0)
  have y (x : Bool) : Square.Close (rate ℓ (sign b 0)*δ) (part P j x*(T*part Q 0 (sign b 0)))
      (T*part Q 0 (sign b 0)*part S 1 x) := by
    cases x
    · rw [Phase3Weft.complement,Phase3Weft.complement]
      exact Tack.yes (l (sign b 0))
    · exact l _
  have z := (y (!(sign b 1))).rproj (part_proj S 1 (sign b 1))
  rw [Matrix.mul_assoc (T*part Q 0 _),← slim_proj S,← slim_proj S,
    (slim S 1).ok.orth _ _ (by cases sign b 1 <;> decide),Matrix.mul_zero,
    Square.Close,sub_zero] at z
  simpa only [S,Sprig.read,slim_proj,Matrix.mul_assoc] using z

#print axioms turn
#print axioms signal
end
end MIPStar.Connes.Phase3Small.Bud
