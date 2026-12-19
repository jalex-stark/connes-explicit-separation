import Connes.Phase3Small.DockRead

/-! A masked old witness suffices on either branch. This also allows
the two restored signs to have arbitrary distinct indices. -/
namespace MIPStar.Connes.Phase3Small.Mast
open Square Matrix AltPort Weft
open Win (sign)
open Mux (Meter)
open Dock (block project)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ} {B : M k}
variable (p u v : Meter Bool d) (q : Meter Bool k)

theorem combine (b' : Bool) (a0 : IsStarProjection B)
    (f : Square.Close a (p.P b'*T) (T*B))
    (g : Square.Close b (u.P true*(T*B)) (T*B*q.P true)) :
    Square.Close (2*(a+a+b+a)) ((project (Dock.block p u v b')).P true*(T*B)) (T*B*q.P true) := by
  refine Dock.round q (Dock.herm _ _ _ _) ?_
  have i := f.rproj a0
  rw [Matrix.mul_assoc T,a0.isIdempotentElem.eq,Matrix.mul_assoc] at i
  have j : Square.Close a (p.P (!b')*(T*B)) 0 := by
    rw [Phase3Gap.complement p b',Matrix.sub_mul,Matrix.one_mul,Square.Close,sub_zero]
    exact i.symm
  have x := (i.lproj (u.proj true)).lproj (p.proj b')
  have y := g.lproj (p.proj b')
  have z := i.rproj (q.proj true)
  rw [Matrix.mul_assoc (p.P b')] at z
  have h := (j.lproj (v.proj true)).lproj (p.proj (!b'))
  rw [Matrix.mul_zero,Matrix.mul_zero] at h
  have e := ((x.trans y).trans z).add h
  rw [add_zero] at e
  simp only [Dock.block,Matrix.add_mul,Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at e
  exact e.mono (by ring_nf; exact le_rfl)

def code (j : J) (b : Bool) : I := if b then (if j=0 then 2 else 1) else 0

def asObs (p : Meter Bool d) (j : J) : Obs d := p.obs (code j)

theorem part_code (j : J) (b : Bool) : part (asObs p j) j b = p.P b := by
  have e : ∀ i a, sign (code i a) i = a := by decide
  apply p.ext
  intro i
  rw [part,Obs.pick,asObs,Meter.obs_at]
  cases i <;> cases b
  · simp [bit,e,p.ok.idem]
  · simp [bit,e,p.ok.orth true false (by decide)]
  · simp [bit,e,p.ok.orth false true (by decide)]
  · simp [bit,e,p.ok.idem]

#print axioms combine
#print axioms part_code
end
end MIPStar.Connes.Phase3Small.Mast
