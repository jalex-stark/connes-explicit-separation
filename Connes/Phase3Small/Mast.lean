import Connes.Phase3Small.DockDelivery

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

#print axioms part_code
end
end MIPStar.Connes.Phase3Small.Mast
