module

public import Connes.Weighted.Interface
public import Connes.Weighted.Endpoints
public import Connes.FiveSharp.WeightedPowers

@[expose] public section
/-! A finite list of weighted unitaries. Every condition used during
the heat estimates, and every relation used after rounding, is on
this list. -/

namespace MIPStar.Connes.Weighted

open Crown Crown.Grid ConnesSeven ThomGame.Analysis FiveSharp

noncomputable section

variable {d : ℕ}

abbrev Test (d : ℕ) := UnitaryMatrix d × UnitaryMatrix d

def Pass (X : CMatrix d) (e : ℝ) (p : Test d) : Prop :=
  WeightedNear X e p.1 p.2

def Passed {ι : Type} (X : CMatrix d) (e : ℝ) (p : ι → Test d) : Prop :=
  ∀ i, Pass X e (p i)

abbrev ShiftSlot := Fin 5 × Fin 5 × Fin 4 × F × F × F × F

def shiftTest (B : Base d) (w : ShiftSlot) : Test d :=
  let (a,b,t,n,i,j,k) := w
  let x := B.H a
  let y := B.H b
  let f := section19 x y
  match t with
  | 0 => (f i j k * x ^ n.val, f (i+n) j (k-n*j))
  | 1 => (f i j k * y ^ n.val, f i (j+n) k)
  | 2 => (f i j k * (x ^ n.val)⁻¹, f (i-n) j (k+n*j))
  | _ => (f i j k * (y ^ n.val)⁻¹, f i (j-n) k)

def rotation (B : Base d) : Fin 3 → Test d :=
  ![(B.r * B.r, B.r⁻¹), (ad B.r B.u, B.v), (ad B.r⁻¹ B.v, B.u)]

/-- Elementary comparisons for the three positive compressing letters. -/
def comparison (B : Base d) : Fin 11 → Test d :=
  ![(ad B.r B.a, B.a), (ad B.r B.b, B.b), (ad B.r B.d1, B.e),
    (ad B.r⁻¹ B.a, B.a), (ad B.r⁻¹ B.b, B.b), (ad B.r⁻¹ B.e, B.d1),
    (ad B.t B.a, B.a), (ad B.t B.b, B.b), (ad B.t B.c, B.c), (ad B.t B.e, B.e),
    (ad B.t B.d1, ck (ck B.c B.a) (ck B.b B.d1))]

/-- Suffixes needed when applying r, t, and r⁻¹ successively. -/
def suffix (B : Base d) : Fin 5 → UnitaryMatrix d :=
  ![1, B.r⁻¹, B.r, B.t⁻¹ * B.r⁻¹, B.t⁻¹ * B.r]

def propagation (B : Base d) (p : Fin 5 × Fin 11) : Test d :=
  let w := suffix B p.1
  let t := comparison B p.2
  (t.1 * w, t.2 * w)

/-- The tests ultimately transferred to the common corner. -/
def targetTest (B : Base d) : Fin 26 → Test d :=
  ![(B.a^19,1), (B.b^19,1), (B.c^19,1), (B.r^3,1),
    (ck B.r B.a,1), (ck B.r B.b,1), (ck B.c B.d1,1),
    (ck (ck B.a B.b) B.a,1), (ck (ck B.a B.b) B.b,1),
    (ck (ck B.c B.a) B.a,1), (ck (ck B.c B.a) B.c,1),
    (ck (ck B.b B.c) B.c,1), (ck (ck B.b B.c) B.b,1),
    (ck B.t B.p,1), (ck B.u B.p,1), (ck B.q B.p,B.u),
    (ck B.t B.a,1), (ck B.t B.b,1), (ck B.t B.c,1), (ck B.t B.e,1),
    (ad B.t B.d1,ck (ck B.c B.a) (ck B.b B.d1)),
    (ck B.z B.a,1), (ck B.z B.b,1), (ck B.z B.c,1), (ck B.z B.r,1),
    (ck B.g B.l,-1)]

abbrev Slot := RootSOS.Witness.Site ⊕ ShiftSlot ⊕ Fin 3 ⊕ (Fin 5 × Fin 11) ⊕ Fin 26

def tests (B : Base d) : Slot → Test d :=
  Sum.elim (endpoints B.shears)
    (Sum.elim (shiftTest B) (Sum.elim (rotation B) (Sum.elim (propagation B) (targetTest B))))

theorem slot_card : Fintype.card Slot ≤ 2^25 := by
  simp only [Slot, ShiftSlot, RootSOS.Witness.Site, RootSOS.Witness.Idx, F,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  norm_num

structure Tested (B : Base d) (X : CMatrix d) (e : ℝ) : Prop where
  shear : Passed X e (endpoints B.shears)
  shift : Passed X e (shiftTest B)
  turn : Passed X e (rotation B)
  propagate : Passed X e (propagation B)
  target : Passed X e (targetTest B)

theorem tested_iff {B : Base d} {X : CMatrix d} {e : ℝ} :
    Tested B X e ↔ Passed X e (tests B) := by
  constructor
  · intro h
    rintro (i|i|i|i|i)
    · exact h.shear i
    · exact h.shift i
    · exact h.turn i
    · exact h.propagate i
    · exact h.target i
  · intro h
    exact ⟨fun i => h (.inl i), fun i => h (.inr (.inl i)),
      fun i => h (.inr (.inr (.inl i))), fun i => h (.inr (.inr (.inr (.inl i)))),
      fun i => h (.inr (.inr (.inr (.inr i))))⟩

#print axioms slot_card
#print axioms tested_iff

end
end MIPStar.Connes.Weighted
