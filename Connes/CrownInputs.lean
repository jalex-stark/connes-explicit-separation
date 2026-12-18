module

public import Connes.CrownCycle

@[expose] public section
/-! SQUARES §5 and FINITE2 (1). Decode the 41 equations into the 17 unsigned
inputs on four chosen unitaries, and transfer the final negative sign. -/
namespace MIPStar.Connes.Crown

open ConnesSeven ConnesCrown ThomGame.Analysis

noncomputable section
variable {d : ℕ}

/-- Four unitaries to which we apply the finite geometric estimate. -/
structure Base (d : ℕ) where
  a : UnitaryMatrix d
  r : UnitaryMatrix d
  t : UnitaryMatrix d
  y : UnitaryMatrix d

namespace Base

variable (B : Base d)

def b := ad B.y B.a
def c := ad B.y B.b
def z := B.y^3
def d1 := ad B.r B.c
def e := ad B.r⁻¹ B.c
def u := ad B.r B.t
def v := ad B.r⁻¹ B.t
def p := ck B.t B.u
def q := ck B.u B.v
def l := ad B.t B.z
def g := ad B.d1 B.l

/-- The separate centralities used in FINITE2 (1). -/
structure Inputs (ε : ℝ) : Prop where
  order : Near ε (B.a^19) 1
  cycle : Near ε (B.r^3) 1
  ra : Near ε (ck B.r B.a) 1
  rb : Near ε (ck B.r B.b) 1
  cd : Near ε (ck B.c B.d1) 1
  za : Near ε (ck B.z B.a) 1
  zr : Near ε (ck B.z B.r) 1
  na : Near ε (ck (ck B.a B.b) B.a) 1
  nb : Near ε (ck (ck B.a B.b) B.b) 1
  tp : Near ε (ck B.t B.p) 1
  up : Near ε (ck B.u B.p) 1
  qp : Near ε (ck B.q B.p) B.u
  ta : Near ε (ck B.t B.a) 1
  tb : Near ε (ck B.t B.b) 1
  tc : Near ε (ck B.t B.c) 1
  te : Near ε (ck B.t B.e) 1
  move : Near ε (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1))

/-- Equivalently, compare the two lamps before forming their quotient. -/
theorem marked {ε : ℝ} :
    Near ε (mark B.a B.r B.t B.y) 1 ↔ Near ε B.g B.l := by
  change Near ε (ck B.d1 B.l) 1 ↔ _
  rw [formula, Near.one_of_mul_inv]
  rfl

/-- The backward rotation is controlled by the cube centrality alone. -/
theorem back {ε : ℝ} (h : Near ε (ck B.z B.a) 1) :
    Near ε B.c (ad B.y⁻¹ B.a) := by
  apply Near.ad_inv.mp
  rw [show ad B.y B.c = ad B.z B.a by
    simp only [c, b, z, ad, pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]]
  exact Near.ad_self.mpr (Near.ck_one.mp h)

/-- Explicit tuple on which the five-factor estimate is applied. -/
def H : Fin 5 → UnitaryMatrix d := ![B.a, B.b, B.c, B.d1, B.e]

/-- Concatenated tuple. Here r is the rotation and t,u,v are positive shears. -/
def G : Fin 9 → UnitaryMatrix d :=
  ![B.a, B.b, B.c, B.d1, B.e, B.r, B.t, B.u, B.v]

/-- Entry order 12,13,21,23,31,32 in the shear certificate. -/
def shears : Fin 6 → UnitaryMatrix d :=
  ![B.t, B.p, B.q, B.u, B.v, ck B.v B.t]

end Base

/-- FINITE2 (1), with the matrix size universally quantified. -/
def Rigidity (δ : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] (B : Base n), B.Inputs δ → Near (1/2) B.g B.l

/-- The letters retained literally from the circuit. -/
def first (X : Fin 27 → UnitaryMatrix d) : Base d := ⟨X 0,X 1,X 2,X 3⟩

variable {X : Fin 27 → UnitaryMatrix d} {ε : ℝ}

private theorem pair {a b w z : UnitaryMatrix d}
    (k : Near ε (b*a) w) (h : Near ε (a*b*w⁻¹) z) : Near (ε+ε) (ck a b) z :=
  (k.inv.left (a*b)).trans h

namespace Rows

variable (h : Rows (Near ε) X (-1))
include h

theorem cc : Near (2*ε) (first X).c (X 5) := by
  exact ((h.b.conj (X 3)).trans h.c).mono (by linarith)

theorem dd : Near (3*ε) (first X).d1 (X 6) :=
  ((h.cc.conj (X 1)).trans h.d).mono (by linarith)

theorem ee : Near (3*ε) (first X).e (X 7) :=
  ((h.cc.conj (X 1)⁻¹).trans h.e).mono (by linarith)

theorem nn : Near (4*ε) (ck (X 0) (first X).b) (X 13) :=
  (((Near.refl (X 0)).comm h.b).trans (pair h.m h.n)).mono (by linarith)

theorem pp : Near (4*ε) (first X).p (X 10) :=
  (((Near.refl (X 2)).comm h.u).trans (pair h.o h.p)).mono (by linarith)

theorem qq : Near (6*ε) (first X).q (X 11) :=
  ((h.u.comm h.v).trans (pair h.s h.q)).mono (by linarith)

theorem za' : Near (3*ε) (ck (first X).z (X 0)) 1 :=
  ((h.z.comm (Near.refl _)).trans h.za).mono (by linarith)

theorem hh : Near (11*ε) (ck (first X).c (X 0)) (X 14) := by
  let B := first X
  have u : ad B.y⁻¹ B.b = X 0 := by unfold B Base.b first ad; dsimp; group
  have w : ck (ad B.y⁻¹ B.a) (X 0) = ad B.y⁻¹ (ck B.a B.b) := by
    rw [← u]
    unfold ck ad
    group
  have m := (B.back h.za').comm (Near.refl (X 0))
  rw [w] at m
  exact ((m.trans (h.nn.conj (X 3)⁻¹)).trans h.h).mono (by linarith)

theorem jj : Near (10*ε) (ck (first X).b (first X).d1) (X 15) :=
  ((h.b.comm h.dd).trans (pair h.db h.j)).mono (by linarith)

theorem order19 : Near (10*ε) ((X 0)^19) 1 := by
  have k := (h.i.mul h.i).trans h.k
  rw [← pow_two, ← pow_mul] at k
  have g := ((k.pow 3).right (X 0)).trans h.a19
  rw [← pow_mul, ← pow_succ] at g
  exact g.mono (by norm_num; linarith)

theorem shifted : Near (48*ε) (ad (X 2) (first X).d1)
    (ck (ck (first X).c (X 0)) (ck (first X).b (first X).d1)) := by
  have m := (h.hh.comm h.jj).trans (pair h.w h.move)
  have k := (h.dd.conj (X 2)).trans h.f
  exact (k.trans m.symm).mono (by linarith)

/-- Substitution bound from the triangle and quadrilateral program. -/
theorem inputs {δ : ℝ} (hδ : 48*ε ≤ δ) : (first X).Inputs δ := by
  have he := h.b.pos
  have le : ε ≤ δ := by linarith
  refine ⟨h.order19.mono (by linarith), h.r3.mono le, h.ra.mono le, ?_, ?_,
    h.za'.mono (by linarith), ?_, ?_, ?_, ?_, ?_, ?_, h.ta.mono le,
    ?_, ?_, ?_, h.shifted.mono hδ⟩
  · exact (((Near.refl _).comm h.b).trans h.rb).mono (by linarith)
  · exact ((h.cc.comm h.dd).trans h.cd).mono (by linarith)
  · exact ((h.z.comm (Near.refl _)).trans h.zr).mono (by linarith)
  · exact ((h.nn.comm (Near.refl _)).trans h.na).mono (by linarith)
  · exact ((h.nn.comm h.b).trans h.nb).mono (by linarith)
  · exact (((Near.refl _).comm h.pp).trans h.tp).mono (by linarith)
  · exact ((h.u.comm h.pp).trans h.up).mono (by linarith)
  · exact (((h.qq.comm h.pp).trans (pair h.x h.qp)).trans h.u.symm).mono (by linarith)
  · exact (((Near.refl _).comm h.b).trans h.tb).mono (by linarith)
  · exact (((Near.refl _).comm h.cc).trans h.tc).mono (by linarith)
  · exact (((Near.refl _).comm h.ee).trans h.te).mono (by linarith)

/-- The last equation forces a separation between the two exact lamp words. -/
theorem final [NeZero d] (he : 23*ε < 1) : ¬ Near (1/2) (first X).g (first X).l := by
  intro hm
  have l : Near (2*ε) (first X).l (X 16) :=
    ((h.z.conj (X 2)).trans h.l).mono (by linarith)
  have g : Near (9*ε) (first X).g (X 18) :=
    ((h.dd.act l).trans h.g).mono (by linarith)
  have u := (g.symm.trans hm).trans l
  have v := h.bad.symm.trans (u.comm (Near.refl (X 16)))
  rw [show ck (X 16) (X 16) = 1 by rw [ck, mul_inv_cancel]] at v
  unfold Near at v
  change unitaryLength (-1 : UnitaryMatrix d) ≤ _ at v
  rw [unitaryLength_neg_one] at v
  linarith

end Rows

/-- Signed matrix obstruction from the geometric estimate, in the original dimension. -/
theorem no_program [NeZero d] {δ : ℝ} (h : Rigidity δ)
    (hδ : 48*ε ≤ δ) (he : 23*ε < 1) : ¬ Program ε X := by
  intro hp
  have u := rows_of_program hp
  exact u.final he (h _ (u.inputs hδ))

#print axioms Rows.inputs
#print axioms Rows.final
#print axioms no_program

end
end MIPStar.Connes.Crown
