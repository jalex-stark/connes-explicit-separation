import Connes.GapFormal.BatchKey

/-! Dinur/paper/costreuse.tex. At a fixed point the slot index has
uniform law. At two fixed points only terms with distinct slots
are retained in the lower bound on the merged leakage. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Hash
open Signal Wire Finset Curve
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F]

local notation "U" => (Draw.uniform (Fin 12))
local notation "Pts" => (Draw.uniform (Point F))
local notation "Axes" => (Draw.uniform (Coord F))
variable (s : Fin 12 ↪ F)

/-- Conditional on one slot point the position index remains uniform (sec:reuse). -/
lemma hidden (f : Fin 12 → Point F → ℝ) :
    (Axes).E (fun z => (U).E (fun i => f i (slot s z i))) =
    (Pts).E (fun x => (U).E (fun i => f i x)) := by
  rw [Draw.flip,(Pts).flip]
  exact Draw.cong _ fun i => Curve.one s i (f i)

/-- Remove coincident slot indices when using the two-point uniform law (sec:reuse). -/
lemma distinct (f : Fin 12 → Fin 12 → Coord F → ℝ) :
    (Axes).E (fun z => (U).E (fun i => (U).E (fun j =>
      if i = j then 0 else f i j (slot s z i,slot s z j)))) =
    (Axes).E (fun z => (U).E (fun i => (U).E (fun j => if i = j then 0 else f i j z))) := by
  rw [(Axes).flip,(Axes).flip (f:=fun z i => (U).E (fun j => if i = j then 0 else f i j z))]
  refine Draw.cong _ fun i => ?_
  rw [(Axes).flip,(Axes).flip (f:=fun z j => if i = j then 0 else f i j z)]
  refine Draw.cong _ fun j => ?_
  by_cases h : i = j
  · simp only [if_pos h]
  simp only [if_neg h]
  exact Curve.two s h (f i j)

/-- An independent slot pair is distinct with probability eleven twelfths (sec:reuse). -/
lemma slot_factor {A : Type} (k : Fin 12 → A) (f : A → A → ℝ) :
    (U).E (fun i => (U).E (fun j => if i = j then 0 else f (k i) (k j))) =
      (11/12)*Prism.pair k f := by
  simp only [Prism.pair,Prism.observe,Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,
    ← Finset.mul_sum]
  ring

variable (b : Codes.Bundle F) (m : Masks F) (h : m.Fits b)
include h

/-- The hidden point and the single slot readout have the required joint law (sec:reuse). -/
theorem marginal (f : Point F → FunctionSet F → ℝ) :
    (bunch F b.law).E (fun u => (U).E fun i => f (member b.slots u i) (b.hash u.2.2 i)) =
    (Pts).E (fun x => m.random.E (f x)) := by
  rw [bunch_E,Draw.flip]
  refine Eq.trans (Draw.cong _ fun k =>
    hidden b.slots (fun i z => f z (b.hash k i))) ?_
  rw [Draw.flip]
  exact Draw.cong _ fun x => h.single (f x)

/-- Distinct batch slots dominate the comparison law at the stated pair factor (sec:reuse). -/
theorem pair_floor (f : Point F → Point F → FunctionSet F → FunctionSet F → ℝ)
    (hf : ∀ x y i j, 0 ≤ f x y i j) :
    (11/12)*Prism.factor*((Pts).E fun x => (Pts).E fun y => m.coupled.E
      fun z => f x y z.1 z.2) ≤
    (bunch F b.law).E (fun u => (U).E fun i => (U).E fun j =>
      if i = j then 0 else
        f (member b.slots u i) (member b.slots u j) (b.hash u.2.2 i) (b.hash u.2.2 j)) := by
  rw [bunch_E,(Axes).flip]
  refine le_trans ?_ (le_of_eq (Draw.cong b.law fun k => (distinct b.slots
    (fun i j z => f z.1 z.2 (b.hash k i) (b.hash k j))).symm))
  rw [b.law.flip,uniform_prod]
  simp only [slot_factor,Draw.scale,mul_assoc]
  simp only [← (Pts).scale]
  refine Draw.mono _ fun x => Draw.mono _ fun y => ?_
  exact mul_le_mul_of_nonneg_left (h.joint (f x y) (hf x y)) (by norm_num)

#print axioms distinct
#print axioms marginal
#print axioms pair_floor
end MIPStar.GapFormal.ScalePrice.Hash
