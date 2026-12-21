import Deprecated.Connes.Phase3Small.DockBase
import Deprecated.Connes.Phase3Small.IvyLink
import Deprecated.Connes.Phase3Gap.PointForce
import Deprecated.Connes.Phase3Gap.Bridge
import Deprecated.Connes.Phase3Gap.Payload

/-! Declarations formerly in `Connes.Phase3Small.Dock` that no main theorem uses. -/

/-! Two old masked columns, each with a full old representative on
Alice, allow an extra virtual representative for their joint sign.
The same rounded observable handles both masks. -/
namespace MIPStar.Connes.Phase3Small.Dock
open Square Matrix AltPort Weft
open Mux (Meter)
open Ivy (single pair)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ}
    {H : M d} {B C E F : M k}

variable (p u v : Meter Bool d) (q : Meter Bool k)

theorem on_bit (b : Bool) : block p u v b * p.P b = p.P b * u.P true * p.P b := by
  rw [block,Matrix.add_mul,Matrix.mul_assoc _ (p.P b),p.ok.idem,
    Matrix.mul_assoc _ (p.P (!b)),p.ok.orth _ _ (by cases b <;> decide),
    Matrix.mul_zero, add_zero]

theorem combine (b' : Bool) (a0 : IsStarProjection B)
    (r : B*q.P true=q.P true*B)
    (f : Square.Close a (p.P b'*T) (T*B))
    (g : Square.Close b (u.P true*T) (T*q.P true)) :
    Square.Close (2*(a+a+b+a)) ((project (block p u v b')).P true*(T*B)) (T*B*q.P true) := by
  refine round q (herm _ _ _ _) ?_
  have i := f.rproj a0
  rw [Matrix.mul_assoc T,a0.isIdempotentElem.eq,Matrix.mul_assoc] at i
  have j : Square.Close a (p.P (!b')*(T*B)) 0 := by
    rw [Phase3Gap.complement p b',Matrix.sub_mul,Matrix.one_mul,Square.Close,sub_zero]
    exact i.symm
  have x := (i.lproj (u.proj true)).lproj (p.proj b')
  have y := (g.rproj a0).lproj (p.proj b')
  rw [Matrix.mul_assoc (u.P true), Matrix.mul_assoc T,← r,← Matrix.mul_assoc T] at y
  have z := i.rproj (q.proj true)
  rw [Matrix.mul_assoc (p.P b')] at z
  have h := (j.lproj (v.proj true)).lproj (p.proj (!b'))
  rw [Matrix.mul_zero,Matrix.mul_zero] at h
  have e := ((x.trans y).trans z).add h
  rw [add_zero] at e
  simp only [block,Matrix.add_mul,Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at e
  exact e.mono (by ring_nf; exact le_rfl)

end
end MIPStar.Connes.Phase3Small.Dock
