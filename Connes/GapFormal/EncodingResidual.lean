import Connes.GapFormal.EncodingDecode

/-! costpacked.tex. Pad all three local residuals and preserve the cubic restriction. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Encoding
open Finset Circuit Feed
open First hiding Record
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

open Lists (Row Rows Cell cells)
open Second (Point)
open SumTest (Record Cubic)
variable (l : Input F X cells) (m : Input F Y cells)

/-- The three padded residuals vanish exactly when all active cells are legal (sec:packed). -/
def residual (u : Record F) (k : Fin 3) : Record F :=
  pad (loc l) (fun i => (laws l).err i k (crop l u))

/-- The three padded residuals vanish exactly on legal records (sec:packed). -/
lemma residual_iff (u : Record F) :
    residual l u = 0 ↔ (laws l).Holds (crop l u) := by
  constructor
  · intro h i k
    exact (padded (loc l) (fun j => (laws l).err j k (crop l u)) i).symm.trans
      (congrFun (congrFun h k) (loc l i))
  intro h
  funext k j
  by_cases e : ∃ i, loc l i = j
  · obtain ⟨i,rfl⟩ := e
    exact (padded (loc l) _ i).trans (h i k)
  · exact exterior (loc l) _ j e

/-- Each coordinate of each residual has degree at most three (sec:packed). -/
lemma residual_cubic (k : Fin 3) (j : Cell) : Cubic (fun u => residual l u k j) := by
  by_cases e : ∃ i, loc l i = j
  · obtain ⟨i,rfl⟩ := e
    simp only [residual,padded]
    exact (laws l).safe i k (loc l)
  · have g : (fun u => residual l u k j) = fun _ => 0 :=
      funext fun _ => exterior _ _ _ e
    rw [g]
    exact Cubic.const 0

#print axioms residual_iff
#print axioms residual_cubic
end MIPStar.GapFormal.ScalePrice.Encoding
