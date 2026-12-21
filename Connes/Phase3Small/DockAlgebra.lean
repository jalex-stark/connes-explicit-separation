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

#print axioms asObs_part
end
end MIPStar.Connes.Phase3Small.Dock
