module

public import Connes.Weighted.Rows

@[expose] public section
/-! Weighted counterparts of the substitutions in CrownInputs.lean.
In particular y is still available for the two rotations of a and for
the motion row before passing to a corner. -/

namespace MIPStar.Connes.Weighted

open ThomGame.Analysis ConnesSeven Crown

variable {d : ℕ} {D : CMatrix d} {ε : ℝ}

/-- Basic weighted data from the circuit in its original dimension. -/
structure Basic (B : Base d) (D : CMatrix d) (ε : ℝ) : Prop where
  a : disp B.a D ≤ ε
  r : disp B.r D ≤ ε
  t : disp B.t D ≤ ε
  y : disp B.y D ≤ ε
  order : Measured D ε (B.a^19) 1
  cycle : Measured D ε (B.r^3) 1
  ra : Measured D ε (ck B.r B.a) 1
  rb : Measured D ε (ck B.r B.b) 1
  cd : Measured D ε (ck B.c B.d1) 1
  za : Measured D ε (ck B.z B.a) 1
  zr : Measured D ε (ck B.z B.r) 1
  na : Measured D ε (ck (ck B.a B.b) B.a) 1
  nb : Measured D ε (ck (ck B.a B.b) B.b) 1
  tp : Measured D ε (ck B.t B.p) 1
  up : Measured D ε (ck B.u B.p) 1
  qp : Measured D ε (ck B.q B.p) B.u
  ta : Measured D ε (ck B.t B.a) 1
  tb : Measured D ε (ck B.t B.b) 1
  tc : Measured D ε (ck B.t B.c) 1
  te : Measured D ε (ck B.t B.e) 1
  move : Measured D ε (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1))
  bad : Measured D ε (ck B.g B.l) (-1)

/-- Adjoin a common right factor when the commutator target is one. -/
theorem local_fixed {x y : UnitaryMatrix d} {α : ℝ}
    (h : Measured D ε (ck x y) 1) (hy : disp y D ≤ α) :
    Measured D (ε+3*α) (ad x y) y := by
  have k := h.mul (Measured.refl hy)
  rwa [formula, inv_mul_cancel_right, one_mul, ← ad] at k

structure Decoded (X : Fin 27 → UnitaryMatrix d) (D : CMatrix d) (ε : ℝ) : Prop where
  letters : ∀ i, disp (X i) D ≤ ε
  rows : Rows (Measured D ε) X (-1)

variable {X : Fin 27 → UnitaryMatrix d}

namespace Decoded

variable (p : Decoded X D ε)
include p

theorem self (i : Fin 27) : Measured D ε (X i) (X i) := Measured.refl (p.letters i)

theorem pair {i j k m : Fin 27}
    (a : Measured D ε (X j * X i) (X k))
    (b : Measured D ε (X i * X j * (X k)⁻¹) (X m)) :
    Measured D (14*ε) (ck (X i) (X j)) (X m) :=
  ((((p.self i).mul (p.self j)).mul a.inv).trans b).mono (by linarith)

theorem cc : Measured D (4*ε) (first X).c (X 5) :=
  ((p.rows.b.conj (X 3)).trans p.rows.c).mono (by linarith only [p.letters 3])

theorem dd : Measured D (7*ε) (first X).d1 (X 6) :=
  ((p.cc.conj (X 1)).trans p.rows.d).mono (by linarith only [p.letters 1])

theorem ee : Measured D (7*ε) (first X).e (X 7) :=
  ((p.cc.conj (X 1)⁻¹).trans p.rows.e).mono (by rw [disp_inv]; linarith only [p.letters 1])

theorem nn : Measured D (28*ε) (ck (X 0) (first X).b) (X 13) :=
  (((p.self 0).comm p.rows.b).trans (p.pair p.rows.m p.rows.n)).mono (by linarith)

theorem pp : Measured D (28*ε) (first X).p (X 10) :=
  (((p.self 2).comm p.rows.u).trans (p.pair p.rows.o p.rows.p)).mono (by linarith)

theorem qq : Measured D (28*ε) (first X).q (X 11) :=
  ((p.rows.u.comm p.rows.v).trans (p.pair p.rows.s p.rows.q)).mono (by linarith)

theorem za : Measured D (15*ε) (ck (first X).z (X 0)) 1 :=
  ((p.rows.z.comm (p.self 0)).trans p.rows.za).mono (by linarith)

theorem back : Measured D (20*ε) (first X).c (ad (X 3)⁻¹ (X 0)) := by
  have h := (local_fixed p.za (p.letters 0)).conj (X 3)⁻¹
  have he : ad (X 3) (first X).c = ad (first X).z (X 0) := by
    simp only [first, Base.c, Base.b, Base.z, ad, pow_succ, pow_zero,
      one_mul, mul_inv_rev, mul_assoc]
  rw [← he, ad_cancel'] at h
  exact h.mono (by rw [disp_inv]; linarith only [p.letters 3])

theorem hh : Measured D (159*ε) (ck (first X).c (X 0)) (X 14) := by
  have h := p.back.comm (p.self 0)
  have he : ck (ad (X 3)⁻¹ (X 0)) (X 0) =
      ad (X 3)⁻¹ (ck (X 0) (first X).b) := by
    simp only [first, Base.b, ck, ad]
    group
  rw [he] at h
  exact ((h.trans (p.nn.conj (X 3)⁻¹)).trans p.rows.h).mono
    (by rw [disp_inv]; linarith only [p.letters 3])

theorem jj : Measured D (76*ε) (ck (first X).b (first X).d1) (X 15) :=
  ((p.rows.b.comm p.dd).trans (p.pair p.rows.db p.rows.j)).mono (by linarith)

theorem shifted : Measured D (2048*ε) (ad (X 2) (first X).d1)
    (ck (ck (first X).c (X 0)) (ck (first X).b (first X).d1)) := by
  have m := (p.hh.comm p.jj).trans (p.pair p.rows.w p.rows.move)
  have k := (p.dd.conj (X 2)).trans p.rows.f
  exact (k.trans m.symm).mono (by linarith only [p.letters 2, p.rows.b.pos])

theorem order : Measured D (49*ε) ((X 0)^19) 1 := by
  have k := (p.rows.i.mul p.rows.i).trans p.rows.k
  rw [← pow_two, ← pow_mul] at k
  have g := ((k.pow 3).mul (p.self 0)).trans p.rows.a19
  rw [← pow_mul, ← pow_succ] at g
  exact g.mono (by norm_num; linarith)

theorem bad : Measured D (2048*ε) (ck (first X).g (first X).l) (-1) := by
  have l : Measured D (4*ε) (first X).l (X 16) :=
    ((p.rows.z.conj (X 2)).trans p.rows.l).mono (by linarith only [p.letters 2])
  have g : Measured D (55*ε) (first X).g (X 18) :=
    ((p.dd.act l).trans p.rows.g).mono (by linarith)
  exact ((g.comm l).trans p.rows.bad).mono (by linarith only [p.rows.b.pos])

theorem basic : Basic (first X) D (2048*ε) := by
  have h0 := p.rows.b.pos
  have h : ε ≤ 2048*ε := by linarith
  refine ⟨(p.letters 0).trans h, (p.letters 1).trans h, (p.letters 2).trans h,
    (p.letters 3).trans h, p.order.mono (by linarith), p.rows.r3.mono h,
    p.rows.ra.mono h, ?_, ?_, p.za.mono (by linarith), ?_, ?_, ?_, ?_, ?_, ?_,
    p.rows.ta.mono h, ?_, ?_, ?_, p.shifted, p.bad⟩
  · exact (((p.self 1).comm p.rows.b).trans p.rows.rb).mono (by linarith)
  · exact ((p.cc.comm p.dd).trans p.rows.cd).mono (by linarith)
  · exact ((p.rows.z.comm (p.self 1)).trans p.rows.zr).mono (by linarith)
  · exact ((p.nn.comm (p.self 0)).trans p.rows.na).mono (by linarith)
  · exact ((p.nn.comm p.rows.b).trans p.rows.nb).mono (by linarith)
  · exact (((p.self 2).comm p.pp).trans p.rows.tp).mono (by linarith)
  · exact ((p.rows.u.comm p.pp).trans p.rows.up).mono (by linarith)
  · exact (((p.qq.comm p.pp).trans (p.pair p.rows.x p.rows.qp)).trans
      p.rows.u.symm).mono (by linarith)
  · exact (((p.self 2).comm p.rows.b).trans p.rows.tb).mono (by linarith)
  · exact (((p.self 2).comm p.cc).trans p.rows.tc).mono (by linarith)
  · exact (((p.self 2).comm p.ee).trans p.rows.te).mono (by linarith)

end Decoded

#print axioms Decoded.basic

end MIPStar.Connes.Weighted
