import Connes.ClipQuery
import Connes.BinaryScore.Score

/-! Signed labels of the compact trit questions. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip

variable {l w : ℕ}

abbrev Bit := Fin 2
abbrev Slot (l w : ℕ) := Fin w ⊕ Fin l
abbrev Draw (l w : ℕ) := Fin l × Pin w
abbrev Label (w : ℕ) := Pin w × Pin w
abbrev Sheet (l w : ℕ) := Corr (Slot l w) (Slot l w) Bit Bit

def yes (x : Pin w) : Slot l w := .inl x.1

def slots : Slot l w ≃ Fin (w+l) := finSumFinEquiv

def row (i : Fin l) : Slot l w := .inr i

def coords (p : Label w) : Fin w × Fin w := (p.1.1,p.2.1)

variable (s : Scheme l w)

def draws := (List.finRange l).flatMap fun i => (s i).tests.map (i,·)
def label (d : Draw l w) : Label w := ((s d.1).key,d.2)
def labels := (draws s).map (label s)
def touched := ((labels s).map coords).dedup

theorem mem_draws (d : Draw l w) : d ∈ draws s ↔ d.2 ∈ (s d.1).tests := by
  rcases d with ⟨i,y⟩
  simp [draws,List.mem_flatMap,List.mem_map]

def mass := (touched s).length + 28 * (draws s).length

#print axioms mem_draws
#print axioms mass
end MIPStar.Connes.PinScore
