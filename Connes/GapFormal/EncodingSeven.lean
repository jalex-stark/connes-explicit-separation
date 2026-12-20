import Connes.GapFormal.EncodingView

/-! costpacked.tex. One summary and three residuals per endpoint. -/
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

/-- One summary position and two groups of three residual positions (sec:packed). -/
abbrev Track := Unit ⊕ (Fin 3 ⊕ Fin 3)

/-- Enumerate the seven positions by finite indices (sec:packed). -/
def order : Fin 7 ≃ Track := Fintype.equivOfCardEq (by
  simp only [Track,Fintype.card_fin,Fintype.card_sum,Fintype.card_unit])

/-- Three residual rows for one player (sec:packed). -/
abbrev Trio (F : Type) := Fin 3 → Record F

/-- Select the summary or one of the two triples of residuals (sec:packed). -/
def rows (s : Record F) (l r : Trio F) (i : Track) : Record F :=
  Sum.elim (fun _ => s) (Sum.elim l r) i

/-- Index the row bundle by the original cell and one of seven tags (sec:packed). -/
def seven (s : Record F) (l r : Trio F) : Rows F :=
  fun j => rows s l r (order j.2) j.1

omit [Field F] in
/-- Equality of the seven rows detects equality of all three components (sec:packed). -/
lemma same {s t : Record F} {l r m n : Trio F} :
    seven s l r = seven t m n ↔ s = t ∧ l = m ∧ r = n := by
  constructor
  · intro h
    have e (i : Track) : rows s l r i = rows t m n i := by
      obtain ⟨j,rfl⟩ := order.surjective i
      exact funext fun c => congrFun h (c,j)
    exact ⟨e (.inl ()),funext fun i => e (.inr (.inl i)),
      funext fun i => e (.inr (.inr i))⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

/-- Every output coordinate has degree at most three (sec:packed). -/
def Safe (f : Record F → Rows F) := ∀ i, Cubic (fun v => f v i)

/-- Assembling the seven rows preserves the coordinate degree bound (sec:packed). -/
lemma safe {s : Record F → Record F} {l r : Record F → Trio F}
    (h : ∀ j, Cubic (fun v => s v j))
    (a : ∀ i j, Cubic (fun v => l v i j))
    (b : ∀ i j, Cubic (fun v => r v i j)) :
    Safe (fun v => seven (s v) (l v) (r v)) := by
  rintro ⟨c,k⟩
  change Cubic (fun v => rows (s v) (l v) (r v) (order k) c)
  rcases order k with _|i|j
  · exact h c
  · exact a i c
  · exact b j c

#print axioms same
#print axioms safe
end MIPStar.GapFormal.ScalePrice.Encoding
