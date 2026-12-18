module

public import Connes.ShortLine.Matrix

@[expose] public section
/-!
# Weighted high classes from two averaging times

Use the shorter channel for the high equivalence relation, and the
longer channel for the actual algebra approximation. Retained and
discarded vertices share a single weighted trace budget.
-/
namespace MIPStar.Connes.ShortBand
open ThomGame.Analysis ShortPole ShortLine Finset
open Bands (mass mass_pos mass_mono exchange gram subtract)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

structure Data (m : ℕ) (I : Type) [NeZero m] [Fintype I] [DecidableEq I] where
  t : Frame m I
  s : Sweep t
  orthogonal : Pairwise (fun i j => t.E i * t.E j = 0)
  sum_one : ∑ i, t.E i = 1
  budget : ℝ
  radii : I → ℝ
  S : Finset I
  lower : ∀ i, (1/2:ℝ)^256 ≤ radii i
  upper : ∀ i ∈ S, radii i ≤ 1/32
  cost : (∑ i : S, radii i.val * mass (t.E i.val)) +
    mass (1 - ∑ i : S, t.E i.val)/32 ≤ budget
  bands : ∀ i ∈ S, ∀ j ∈ S, Band t i j (max (radii i) (radii j))

namespace Data

variable (d : Data m I)

abbrev E := d.t.E
abbrev F := d.s.L
abbrev one := d.s.one
abbrev trace := d.s.trace
abbrev projection := d.t.projection
abbrev nonzero := d.t.nonzero
abbrev block (i : d.S) := d.E i.val
abbrev rad (i : d.S) := d.radii i.val
abbrev high (i j : d.S) := High d.t i.val j.val
abbrev retained := ∑ i : d.S, d.rad i * mass (d.block i)
abbrev sub := ∑ i : d.S, d.block i
abbrev loss := mass (1-d.sub)

theorem rad_pos (i : d.S) : 0 < d.rad i :=
  (show (0:ℝ) < (1/2)^256 by positivity).trans_le (d.lower _)
theorem small (i : d.S) : d.rad i ≤ 1/32 := d.upper _ i.property

theorem band (i j : d.S) : Band d.t i.val j.val (max (d.rad i) (d.rad j)) :=
  d.bands _ i.property _ j.property

theorem equivalence : Equivalence d.high := by
  refine ⟨fun i => reflexive d.t _,fun {_ _} h => High.symm h,?_⟩
  intro i j k h h'
  exact ShortPole.trans h h' (d.band i j) (d.band k j) (d.band i k)
    ((d.rad_pos i).le.trans (le_max_left ..)) ((d.rad_pos k).le.trans (le_max_left ..))
    (max_le (d.small i) (d.small j)) (max_le (d.small k) (d.small j))
    (max_le (d.small i) (d.small k))

structure Anchor (d : Data m I) where
  o : d.S → d.S
  same : ∀ i j, d.high i j ↔ o i = o j
  minimum : ∀ i, d.rad (o i) ≤ d.rad i
  idem : ∀ i, o (o i) = o i
  link : ∀ i, Link d.t i.val (o i).val (d.rad i)

end Data

private theorem minimum {J : Type} [Fintype J] (r : J → J → Prop) (he : Equivalence r)
    (w : J → ℝ) :
    ∃ o : J → J, (∀ i j, r i j ↔ o i = o j) ∧
      (∀ i, w (o i) ≤ w i) ∧ (∀ i, o (o i) = o i) := by
  classical
  let S := fun i => univ.filter (fun j => w j < w i)
  obtain ⟨o,h,ht,hm,hid⟩ := exists_finite_class_minimum r he (fun i => (S i).card)
  refine ⟨o,fun i j => ⟨ht i j,fun hij => he.trans (h i) (hij ▸ he.symm (h j))⟩,?_,hid⟩
  intro i
  by_contra! hi
  have hl : S i ⊂ S (o i) := by
    refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hj).2).trans hi⟩,?_⟩
    intro hh
    exact (lt_irrefl (w i)) (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i,hi⟩))).2
  exact (card_lt_card hl).not_ge (hm i i (he.refl i))

theorem Data.classify (d : Data m I) : Nonempty d.Anchor := by
  obtain ⟨o,he,hm,hi⟩ := minimum _ d.equivalence d.rad
  have h (i : d.S) : Nonempty (Link d.t i.val (o i).val (d.rad i)) := by
    have hb := d.band i (o i)
    rw [max_eq_left (hm i)] at hb
    exact High.link ((he i _).mpr (hi i).symm) hb (d.rad_pos i).le (d.small i)
  exact ⟨o,he,hm,hi,fun i => Classical.choice (h i)⟩

end
end MIPStar.Connes.ShortBand
