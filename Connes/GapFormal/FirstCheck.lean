import Connes.GapFormal.FirstIndicator

/-! costfirst.tex. Two comparison bits, interpolated independently on each side. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)


/-- The same two comparison maps are used at all positions (sec:intermediate). -/
structure Check where
  bit : Bool → Fin 2 → Fin 128 → Fin 128 → Fin 4 → Bit
  win : ∀ x y a b, Seed.G.V x y a b = true ↔
    ∀ i, bit false i x y a = bit true i x y b

/-- Construct the two comparison bits from the recoded verifier (sec:intermediate). -/
lemma checks : Nonempty Check := by
  obtain ⟨f,g,h⟩ := Seed.summary
  let l : Seed.Label ≃ Digit := Fintype.equivOfCardEq (by
    simp only [Seed.Label,Digit,Bit,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
      Fintype.card_fin,ZMod.card]
    decide)
  refine ⟨fun d i x y a => if d then l (g x y a) i else l (f x y a) i,?_⟩
  intro x y a b
  rw [h,← l.injective.eq_iff,funext_iff]
  rfl

/-- Pair of first-power question addresses (sec:intermediate). -/
abbrev Pair (F : Type) := Addr F × Addr F

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

variable (c : Check)
/-- Interpolate a comparison bit in the two question letters (sec:intermediate). -/
def tab (d : Bool) (i : Fin 2) (p : Pair F) (z : Wide.V F) (a : Fin 4) :=
  ∑ u, flags r e p.1 z u * ∑ v, flags r e p.2 z v * ↑₂ (c.bit d i u v a)

/-- Also interpolate the local answer by a cubic selector (sec:intermediate). -/
def summary (d : Bool) (i : Fin 2) (p : Pair F) (z : Wide.V F) (y : F) :=
  ∑ a, tab r e c d i p z a*(1+(y+r.sym a)^3)

/-- The table gives the required bit for the actual questions on the grid (sec:intermediate). -/
lemma tab_exact (q : Fintype.card F = 2^18) (d : Bool) (i : Fin 2) (p : Pair F)
    (x : Cells) (a : Fin 4) :
    tab r e c d i p (grid r x) a =
      ↑₂ (c.bit d i (letter e p.1 (position e x)) (letter e p.2 (position e x)) a) := by
  simp [tab,flags_exact r e q]

/-- The summary reproduces that bit on the grid for a legal answer symbol (sec:intermediate). -/
theorem summary_exact (q : Fintype.card F = 2^18) (d : Bool) (i : Fin 2) (p : Pair F)
    (x : Cells) (a : Fin 4) :
    summary r e c d i p (grid r x) (r.sym a) =
      ↑₂ (c.bit d i (letter e p.1 (position e x)) (letter e p.2 (position e x)) a) := by
  simp [summary,r.select,tab_exact r e c q]

#print axioms checks
#print axioms summary_exact
end MIPStar.GapFormal.ScalePrice.First
