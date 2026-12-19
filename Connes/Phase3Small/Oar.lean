import Connes.Phase3Small.Crew

namespace MIPStar.Connes.Phase3Small.Oar
open Crew

def first : Gates := fun x =>
  if x=7 ∨ x=33 ∨ x=46 ∨ x=47 then some 0 else
  if x=16 ∨ x=32 ∨ x=34 ∨ x=41 ∨ x=43 then some 1 else
  if x=5 ∨ x=26 ∨ x=36 ∨ x=39 then some 2 else
  none

def second : Gates := fun x =>
  if x=46 ∨ x=47 then some 0 else
  if x=16 ∨ x=34 ∨ x=41 ∨ x=43 then some 1 else
  none

def third : Gates := fun x =>
  if x=46 ∨ x=47 then some 0 else
  if x=16 then some 1 else
  none

theorem frame : Frame first := by decide

#print axioms frame
end MIPStar.Connes.Phase3Small.Oar
