import Connes.Phase3Small.Crew

namespace MIPStar.Connes.Phase3Small.Deck
open Crew

def first : Gates := fun x =>
  if x=7 ∨ x=10 ∨ x=33 then some 0 else
  if x=16 ∨ x=34 ∨ x=43 then some 1 else
  if x=39 ∨ x=41 ∨ x=46 then some 2 else none

def second : Gates := fun x =>
  if x=10 then some 0 else
  if x=16 ∨ x=34 ∨ x=43 then some 1 else
  if x=41 ∨ x=46 then some 2 else none

def third : Gates := fun x =>
  if x=10 then some 0 else
  if x=16 then some 1 else
  if x=41 ∨ x=46 then some 2 else none

def fourth : Gates := fun x =>
  if x=10 then some 0 else if x=46 then some 2 else none

def fifth : Gates := fun x => if x=10 then some 0 else none

theorem frame : Frame first := by decide

#print axioms frame
end MIPStar.Connes.Phase3Small.Deck
