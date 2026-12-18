module

public import Connes.CrownInputs
public import Mathlib.Tactic.FinCases

@[expose] public section
/-! FINITE2 §2. Quantitative central commutator laws on all ten cyclic pairs.
The ordered versions are included because the grid argument distinguishes x and y. -/
namespace MIPStar.Connes.Crown

open ConnesSeven ThomGame.Analysis

variable {d : ℕ} {x y x' y' z : UnitaryMatrix d} {δ α β : ℝ}

theorem ad_ck (r x y : UnitaryMatrix d) : ad r (ck x y) = ck (ad r x) (ad r y) := by
  unfold ad ck
  group

theorem ad_pow (r x : UnitaryMatrix d) (n : ℕ) : ad r (x^n) = (ad r x)^n := by
  induction n with
  | zero => simp [ad]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    unfold ad
    group

theorem ad_one (r : UnitaryMatrix d) : ad r 1 = 1 := by rw [ad, mul_one, mul_inv_cancel]

theorem ad_cancel (x y : UnitaryMatrix d) : ad x (ad x⁻¹ y) = y := by unfold ad; group

theorem ad_cancel' (x y : UnitaryMatrix d) : ad x⁻¹ (ad x y) = y := by unfold ad; group

theorem ad_twice (h : Near δ (x^3) 1) (y : UnitaryMatrix d) :
    Near (2*δ) (ad x (ad x y)) (ad x⁻¹ y) := by
  apply Near.ad_inv.mp
  rw [show ad x (ad x (ad x y)) = ad (x^3) y by
    simp only [ad, pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]]
  have m := h.act (Near.refl y)
  rw [show ad (1 : UnitaryMatrix d) y = y by rw [ad, one_mul, inv_one, mul_one]] at m
  exact m.mono (by linarith)

theorem ad_twice' (h : Near δ (x^3) 1) (y : UnitaryMatrix d) :
    Near (2*δ) (ad x⁻¹ (ad x⁻¹ y)) (ad x y) := by
  have u := h.inv
  rw [← inv_pow, inv_one] at u
  simpa only [inv_inv] using ad_twice u y

theorem Near.inv_first (h : Near δ (ck x y) 1) : Near δ (ck x⁻¹ y) 1 := by
  have w := ((Near.ck_one.mp h).symm.left x⁻¹).right x⁻¹
  apply Near.ck_one.mpr
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right, mul_inv_cancel, mul_one]
    using w

/-- Both centralities for a single pair of cyclic generators. -/
structure Pair (δ : ℝ) (x y : UnitaryMatrix d) : Prop where
  first : Near δ (ck (ck x y) x) 1
  second : Near δ (ck (ck x y) y) 1

namespace Pair

theorem mono (h : Pair δ x y) (m : δ ≤ α) : Pair α x y := ⟨h.first.mono m,h.second.mono m⟩

theorem symm (h : Pair δ x y) : Pair δ y x := by
  rw [show Pair δ y x ↔ Near δ (ck (ck y x) y) 1 ∧ Near δ (ck (ck y x) x) 1 from
    ⟨fun f => ⟨f.first,f.second⟩,fun f => ⟨f.1,f.2⟩⟩,
    show ck y x = (ck x y)⁻¹ by unfold ck; group]
  exact ⟨h.second.inv_first,h.first.inv_first⟩

theorem of_comm (h : Near δ (ck x y) 1) : Pair (2*δ) x y := by
  have m (z : UnitaryMatrix d) : Near (2*δ) (ck (ck x y) z) 1 := by
    have u := h.comm (Near.refl z)
    rw [show ck (1 : UnitaryMatrix d) z = 1 by rw [ck, one_mul, mul_one, mul_inv_cancel]] at u
    exact u.mono (by linarith)
  exact ⟨m x,m y⟩

theorem diag (h : 0 ≤ δ) (x : UnitaryMatrix d) : Pair δ x x := by
  have n : Near 0 (ck x x) 1 := by rw [ck, mul_inv_cancel]; exact .refl _
  exact (of_comm n).mono (by linarith)

theorem rotate (h : Pair δ x y) {r : UnitaryMatrix d}
    (a : Near α (ad r x) x') (b : Near β (ad r y) y') :
    Pair (δ+6*(α+β)) x' y' := by
  have u := h.first.conjugate_one r
  have v := h.second.conjugate_one r
  rw [ad_ck] at u v
  have p := a.pos
  have q := b.pos
  exact ⟨(((a.comm b).comm a).symm.trans u).mono (by linarith),
    (((a.comm b).comm b).symm.trans v).mono (by linarith)⟩

end Pair

namespace Base.Inputs

variable {B : Base d} (h : B.Inputs δ)
include h

theorem pos : 0 ≤ δ := h.cycle.pos

theorem orders (i : Fin 5) : Near δ ((B.H i)^19) 1 := by
  have aux (x : UnitaryMatrix d) (a : Near δ (x^19) 1) (r : UnitaryMatrix d) :
      Near δ ((ad r x)^19) 1 := by
    have e := a.conj r
    rwa [ad_pow, ad_one] at e
  have b := aux _ h.order B.y
  have c := aux _ b B.y
  fin_cases i
  · exact h.order
  · exact b
  · exact c
  · exact aux _ c B.r
  · exact aux _ c B.r⁻¹

/-- All ten central commutator pairs from the 17 input tolerances. -/
theorem pairs (i j : Fin 5) : Pair (512*δ) (B.H i) (B.H j) := by
  have hd := h.pos
  have ab : Pair δ B.a B.b := ⟨h.na,h.nb⟩
  have bc : Pair δ B.b B.c := (ab.rotate (Near.refl B.b) (Near.refl B.c)).mono (by linarith)
  have za : Near δ (ad B.y B.c) B.a := Near.ad_inv.mpr (B.back h.za)
  have ca : Pair (7*δ) B.c B.a := (bc.rotate (Near.refl B.c) za).mono (by linarith)
  have ar := Near.ad_self.mpr (Near.ck_one.mp h.ra)
  have br := Near.ad_self.mpr (Near.ck_one.mp h.rb)
  have ar' := Near.ad_inv.mp ar
  have br' := Near.ad_inv.mp br
  have da := ca.rotate (Near.refl B.d1) ar
  have db := bc.symm.rotate (Near.refl B.d1) br
  have ea := ca.rotate (Near.refl B.e) ar'.symm
  have eb := bc.symm.rotate (Near.refl B.e) br'.symm
  have cd := Pair.of_comm h.cd
  have de := cd.rotate (Near.refl B.d1) (ad_twice h.cycle B.c)
  have ce : Near 0 (ad B.r⁻¹ B.d1) B.c := by
    rw [d1, ad_cancel']; exact .refl _
  have ec := cd.rotate (Near.refl B.e) ce
  have all (x y : UnitaryMatrix d) {a : ℝ} (m : Pair a x y) (u : a ≤ 512*δ) :
      Pair (512*δ) x y ∧ Pair (512*δ) y x := ⟨m.mono u, m.symm.mono u⟩
  have a1 := all _ _ ab (by linarith)
  have a2 := all _ _ bc (by linarith)
  have a3 := all _ _ ca (by linarith)
  have a4 := all _ _ da (by linarith)
  have a5 := all _ _ db (by linarith)
  have a6 := all _ _ ea (by linarith)
  have a7 := all _ _ eb (by linarith)
  have a8 := all _ _ cd (by linarith)
  have a9 := all _ _ de (by linarith)
  have a10 := all _ _ ec (by linarith)
  have dd (x : UnitaryMatrix d) := Pair.diag (show 0 ≤ 512*δ by linarith) x
  fin_cases i <;> fin_cases j
  · exact dd _
  · exact a1.1
  · exact a3.2
  · exact a4.2
  · exact a6.2
  · exact a1.2
  · exact dd _
  · exact a2.1
  · exact a5.2
  · exact a7.2
  · exact a3.1
  · exact a2.2
  · exact dd _
  · exact a8.1
  · exact a10.2
  · exact a4.1
  · exact a5.1
  · exact a8.2
  · exact dd _
  · exact a9.1
  · exact a6.1
  · exact a7.1
  · exact a10.1
  · exact a9.2
  · exact dd _

#print axioms orders
#print axioms pairs

end Base.Inputs
end MIPStar.Connes.Crown
