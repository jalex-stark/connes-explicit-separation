module

public import Connes.Weighted.Source

@[expose] public section
/-! Separate the generator displacements from the larger errors of
derived words. This is needed for the long right-weighted section
identities in the characteristic-19 calculation. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted ConnesSeven FiveSharp
variable {d : ℕ} {D : CMatrix d} {ε α β : ℝ}
  {x x' y y' : UnitaryMatrix d}

theorem comm_pair (p : WeightedNear D α x x') (q : WeightedNear D β y y') :
    WeightedNear D (2*α + 2*β + 4*disp x D + 6*disp y D)
      (ck x y) (ck x' y') := by
  rw [formula,formula]
  apply (((p.mul q).mul p.inv).mul q.inv).mono
  rw [disp_inv,disp_inv]
  linarith

theorem measured_one (p : WeightedNear D ε x 1) (h : disp x D ≤ ε) :
    Measured D ε x 1 :=
  ⟨p,h,(disp_one D).le.trans p.pos⟩

structure Raw (B : Base d) (D : CMatrix d) (ε : ℝ) : Prop where
  basic : Basic B D (12288*ε)
  a : disp B.a D ≤ ε
  r : disp B.r D ≤ ε
  t : disp B.t D ≤ ε
  y : disp B.y D ≤ ε
  order : Measured D (294*ε) (B.a^19) 1
  cycle : Measured D (6*ε) (B.r^3) 1
  ra : Measured D (6*ε) (ck B.r B.a) 1
  rb : Measured D (40*ε) (ck B.r B.b) 1
  cd : Measured D (140*ε) (ck B.c B.d1) 1
  za : Measured D (36*ε) (ck B.z B.a) 1
  na : Measured D (168*ε) (ck (ck B.a B.b) B.a) 1
  nb : Measured D (168*ε) (ck (ck B.a B.b) B.b) 1
  tp : Measured D (1400*ε) (ck B.t B.p) 1
  up : Measured D (1400*ε) (ck B.u B.p) 1
  qp : Measured D (2500*ε) (ck B.q B.p) B.u

theorem decode {X : Fin 27 → UnitaryMatrix d} (p : Decoded X D (6*ε))
    (t : ∀ i, disp (X i) D ≤ ε) : Raw (first X) D ε := by
  have hp := (disp_pos _ _).trans (t 0)
  let B := first X
  have hy : disp B.y D ≤ ε := t 3
  have hr : disp B.r D ≤ ε := t 1
  have ha : disp B.a D ≤ ε := t 0
  have hb : disp B.b D ≤ 3*ε := (ad_disp _ _ _).trans (by linarith only [ha,hy])
  have hc : disp B.c D ≤ 5*ε := (ad_disp _ _ _).trans (by linarith only [hb,hy])
  have hd : disp B.d1 D ≤ 7*ε := (ad_disp _ _ _).trans (by linarith only [hr,hc])
  have hz : disp B.z D ≤ 3*ε := by
    apply (disp_pow B.y 3 D).trans
    rw [Nat.cast_ofNat]
    linarith
  have hz' : disp (X 3^3) D ≤ 3*ε := hz
  have bn : WeightedNear D (6*ε) B.b (X 4) := p.rows.b.near
  have cn : Measured D (14*ε) B.c (X 5) :=
    ((p.rows.b.conj B.y).trans p.rows.c).mono (by linarith only [hy])
  have dn : Measured D (22*ε) B.d1 (X 6) :=
    ((cn.conj B.r).trans p.rows.d).mono (by linarith only [hr])
  have nn : WeightedNear D (50*ε) (ck B.a B.b) (X 13) := by
    have b := p.rows.m.near.inv.left (X 0 * X 4)
    have v : WeightedNear D (16*ε) (ck (X 0) (X 4)) (X 13) :=
      (b.trans p.rows.n.near).mono
        (by linarith only [disp_mul (X 4) (X 0) D,t 4,t 0])
    exact ((comm_pair (WeightedNear.refl D B.a) bn).trans v).mono
      (by linarith only [ha,hb])
  have dm : disp (ck B.a B.b) D ≤ 8*ε :=
    (disp_ck _ _ _).trans (by linarith only [ha,hb])
  refine ⟨by rw [show (12288:ℝ)*ε = 2048*(6*ε) by ring]; exact p.basic, ha,hr,t 2,hy,
    p.order.mono (by linarith), p.rows.r3, p.rows.ra,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact measured_one (((comm_pair (WeightedNear.refl D B.r) bn).trans p.rows.rb.near).mono
      (by linarith only [hr,hb])) ((disp_ck _ _ _).trans (by linarith only [hr,hb,hp]))
  · exact measured_one (((comm_pair cn.near dn.near).trans p.rows.cd.near).mono
      (by linarith only [hc,hd])) ((disp_ck _ _ _).trans (by linarith only [hc,hd,hp]))
  · exact measured_one (((comm_pair p.rows.z.near (WeightedNear.refl D B.a)).trans
      p.rows.za.near).mono (by linarith only [hz',ha]))
      ((disp_ck _ _ _).trans (by linarith only [hz,ha,hp]))
  · exact measured_one (((comm_pair nn (WeightedNear.refl D B.a)).trans p.rows.na.near).mono
      (by linarith only [dm,ha,hp])) ((disp_ck _ _ _).trans (by linarith only [dm,ha,hp]))
  · exact measured_one (((comm_pair nn bn).trans p.rows.nb.near).mono
      (by linarith only [dm,hb])) ((disp_ck _ _ _).trans (by linarith only [dm,hb,hp]))
  · exact (((p.self 2).comm p.pp).trans p.rows.tp).mono (by linarith only [hp])
  · exact ((p.rows.u.comm p.pp).trans p.rows.up).mono (by linarith only [hp])
  · exact (((p.qq.comm p.pp).trans (p.pair p.rows.x p.rows.qp)).trans
      p.rows.u.symm).mono (by linarith only [hp])

#print axioms decode
end MIPStar.Connes.Accel
