import Connes.Phase3Small.DockWide

namespace MIPStar.Connes.Phase3Small.Dock
open Square Matrix AltPort Weft
open Win (sign)
open Tide (slim slim_proj)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c δ : ℝ}
    {S : M d} {B C E F : M k}
    (p q : Meter Bool d) (u : Meter Bool k)

def asObs (q : Meter Bool d) : Obs d := q.obs fun b => if b then 2 else 0

theorem asObs_part (b : Bool) : part (asObs q) 0 b = q.P b := by
  apply q.ext
  intro i
  rw [part,Obs.pick,asObs,Meter.obs_at]
  cases i <;> cases b
  · simp [bit,show sign 0 0 = false by decide,q.ok.idem]
  · simp [bit,show sign 0 0 = false by decide,q.ok.orth true false (by decide)]
  · simp [bit,show sign 2 0 = true by decide,q.ok.orth false true (by decide)]
  · simp [bit,show sign 2 0 = true by decide,q.ok.idem]

theorem shift (f : Square.Close a (p.P true*T) (T*u.P true)) :
    Step (2*a) T T (Clip.reflect (p.proj true)) (Clip.reflect (u.proj true)) := by
  have h := f.symm.add f.symm
  rw [two_mul,Step,L,R,Square.Close]
  rw [show (Clip.reflect (p.proj true)).val*T - T*(Clip.reflect (u.proj true)).val =
      T*u.P true + T*u.P true - (p.P true*T+p.P true*T) by
    simp only [Clip.reflect, Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_one,Matrix.one_mul]
    abel]
  exact h

theorem weak (hs : IsStarProjection S)
    (m : Square.Close a (T*B+T*C) T)
    (v : Square.Close b (q.P true*(T*B)) (T*E))
    (w : Square.Close c (q.P true*(T*C)) (T*F))
    {l r : ℝ}
    (f : Square.Close l (S*(p.P true*(T*B))) (p.P true*(T*E)))
    (g : Square.Close r (S*(p.P true*(T*C))) (p.P true*(T*F))) :
    Square.Close (a+(b+c)+(l+r)+a) (p.P true*(q.P true*T)) (S*(p.P true*T)) := by
  have m₁ := (m.symm.lproj (q.proj true)).lproj (p.proj true)
  have m₂ := (m.lproj (p.proj true)).lproj hs
  have vw := (v.add w).lproj (p.proj true)
  have fg := f.add g
  simp only [Matrix.mul_add] at m₁ m₂ vw
  exact ((m₁.trans vw).trans fg.symm).trans m₂

set_option maxHeartbeats 1800000 in
theorem price (hs : IsStarProjection S) (e : IsStarProjection E) (h : IsStarProjection F)
    (hp : 0 ≤ δ)
    (s : Square.Close (19000*δ) (p.P true*T) (T*u.P true))
    (m : Square.Close (15000*δ) (T*B+T*C) T)
    (v : Square.Close (52000*δ) (q.P true*(T*B)) (T*E))
    (w : Square.Close (84000*δ) (q.P true*(T*C)) (T*F))
    (f : Square.Close (24000*δ) (S*(p.P true*(T*B))) (p.P true*(T*E)))
    (g : Square.Close (29000*δ) (S*(p.P true*(T*C))) (p.P true*(T*F))) :
    size (q.P true*p.P true*T-p.P true*q.P true*T)^2 ≤ (473000*δ)^2 := by
  have z := weak p q hs m v w f g
  rw [← Matrix.mul_assoc] at v w
  have t := Phase3Gap.Fork.combined (q.proj true) e h m v w
  apply (comm_bound p q hs (shift p u s) t z).trans
  linarith only [sq_nonneg δ]

#print axioms price
#print axioms asObs_part
end
end MIPStar.Connes.Phase3Small.Dock
