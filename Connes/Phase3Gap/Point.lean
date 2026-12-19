import Connes.CrestDelta
import Connes.Accel.Raw
import Connes.SixGate

/-! The weighted obstruction needs four controlled displacements and
eighteen comparisons with different tolerances. Charge them separately
on the same rectangular vector before passing to its positive weight. -/
namespace MIPStar.Connes.Phase3Gap.Point
open AltPort Crown Weighted ConnesSeven FiveSharp Accel Square Crest
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32768
variable {d k : ℕ} {D : CMatrix d} {B : Base d} {Z : Rect d k}
  {η ε θ : ℝ}

def Witness (θ : ℝ) : Prop :=
  ∃ (d : ℕ) (_ : NeZero d) (B : Base d) (D : CMatrix d),
    Accel.Raw B D (2*(71/100*θ)) ∧ IsSelfAdjoint D ∧ hsNorm D = 1

structure Send (B : Base d) (C : Base k) (Z : Rect d k) (θ : ℝ) : Prop where
  a : Step θ Z Z B.a C.a
  r : Step θ Z Z B.r C.r
  t : Step θ Z Z B.t C.t
  y : Step θ Z Z B.y C.y

structure Terms (B : Base d) (R : ℕ → U d → U d → Prop) : Prop where
  order : R 294 (B.a^19) 1
  cycle : R 6 (B.r^3) 1
  ra : R 6 (ck B.r B.a) 1
  rb : R 40 (ck B.r B.b) 1
  cd : R 140 (ck B.c B.d1) 1
  za : R 36 (ck B.z B.a) 1
  zr : R 12288 (ck B.z B.r) 1
  na : R 168 (ck (ck B.a B.b) B.a) 1
  nb : R 168 (ck (ck B.a B.b) B.b) 1
  tp : R 1400 (ck B.t B.p) 1
  up : R 1400 (ck B.u B.p) 1
  qp : R 2500 (ck B.q B.p) B.u
  ta : R 12288 (ck B.t B.a) 1
  tb : R 12288 (ck B.t B.b) 1
  tc : R 12288 (ck B.t B.c) 1
  te : R 12288 (ck B.t B.e) 1
  move : R 12288 (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1))
  bad : R 12288 (ck B.g B.l) (-1)

theorem Terms.pay {R S : ℕ → U d → U d → Prop} (s : Terms B R)
    (h : ∀ {j x y}, R j x y → S j x y) : Terms B S :=
  ⟨h s.order,h s.cycle,h s.ra,h s.rb,h s.cd,h s.za,
   h s.zr,h s.na,h s.nb,h s.tp,h s.up,h s.qp,
   h s.ta,h s.tb,h s.tc,h s.te,h s.move,h s.bad⟩

theorem input (f : Terms B (fun j => WeightedNear D ((j:ℝ)*ε)))
    (a : disp B.a D ≤ ε) (r : disp B.r D ≤ ε) (t : disp B.t D ≤ ε)
    (y : disp B.y D ≤ ε) : Accel.Raw B D ε := by
  have p := (disp_pos _ _).trans a
  have b : disp B.b D ≤ 3*ε := (ad_disp _ _ _).trans (by linarith only [y,a])
  have c : disp B.c D ≤ 5*ε := (ad_disp _ _ _).trans (by linarith only [y,b])
  have u : disp B.u D ≤ 3*ε := (ad_disp _ _ _).trans (by linarith only [r,t])
  have v : disp B.v D ≤ 3*ε := (ad_disp _ _ _).trans (by rw [disp_inv]; linarith only [r,t])
  have x : disp B.d1 D ≤ 7*ε := (ad_disp _ _ _).trans (by linarith only [r,c])
  have e : disp B.e D ≤ 7*ε := (ad_disp _ _ _).trans (by rw [disp_inv]; linarith only [r,c])
  have z : disp B.z D ≤ 3*ε := (disp_pow B.y 3 D).trans (by push_cast; linarith only [y])
  have m : disp B.p D ≤ 8*ε := (disp_ck _ _ _).trans (by linarith only [t,u])
  have q : disp B.q D ≤ 12*ε := (disp_ck _ _ _).trans (by linarith only [u,v])
  have n : disp (ck B.a B.b) D ≤ 8*ε :=
    (disp_ck _ _ _).trans (by linarith only [a,b])
  have w : disp (ck B.c B.a) D ≤ 12*ε :=
    (disp_ck _ _ _).trans (by linarith only [c,a])
  have h : disp (ck B.b B.d1) D ≤ 20*ε :=
    (disp_ck _ _ _).trans (by linarith only [b,x])
  have l : disp B.l D ≤ 5*ε := (ad_disp _ _ _).trans (by linarith only [t,z])
  have g : disp B.g D ≤ 19*ε := (ad_disp _ _ _).trans (by linarith only [x,l])
  have k_order : Measured D (294*ε) (B.a^19) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.order,
      (disp_pow B.a 19 D).trans (by push_cast; linarith only [p,a]),
      (disp_one D).le.trans (by positivity)⟩
  have k_cycle : Measured D (6*ε) (B.r^3) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.cycle,
      (disp_pow B.r 3 D).trans (by push_cast; linarith only [p,r]),
      (disp_one D).le.trans (by positivity)⟩
  have k_ra : Measured D (6*ε) (ck B.r B.a) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.ra,
      (disp_ck _ _ _).trans (by linarith only [p,r,a]),
      (disp_one D).le.trans (by positivity)⟩
  have k_rb : Measured D (40*ε) (ck B.r B.b) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.rb,
      (disp_ck _ _ _).trans (by linarith only [p,r,b]),
      (disp_one D).le.trans (by positivity)⟩
  have k_cd : Measured D (140*ε) (ck B.c B.d1) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.cd,
      (disp_ck _ _ _).trans (by linarith only [p,c,x]),
      (disp_one D).le.trans (by positivity)⟩
  have k_za : Measured D (36*ε) (ck B.z B.a) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.za,
      (disp_ck _ _ _).trans (by linarith only [p,z,a]),
      (disp_one D).le.trans (by positivity)⟩
  have k_zr : Measured D (12288*ε) (ck B.z B.r) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.zr,
      (disp_ck _ _ _).trans (by linarith only [p,z,r]),
      (disp_one D).le.trans (by positivity)⟩
  have k_na : Measured D (168*ε) (ck (ck B.a B.b) B.a) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.na,
      (disp_ck _ _ _).trans (by linarith only [p,n,a]),
      (disp_one D).le.trans (by positivity)⟩
  have k_nb : Measured D (168*ε) (ck (ck B.a B.b) B.b) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.nb,
      (disp_ck _ _ _).trans (by linarith only [p,n,b]),
      (disp_one D).le.trans (by positivity)⟩
  have k_tp : Measured D (1400*ε) (ck B.t B.p) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.tp,
      (disp_ck _ _ _).trans (by linarith only [p,t,m]),
      (disp_one D).le.trans (by positivity)⟩
  have k_up : Measured D (1400*ε) (ck B.u B.p) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.up,
      (disp_ck _ _ _).trans (by linarith only [p,u,m]),
      (disp_one D).le.trans (by positivity)⟩
  have k_qp : Measured D (2500*ε) (ck B.q B.p) B.u :=
    ⟨by simpa only [Nat.cast_ofNat] using f.qp,
      (disp_ck _ _ _).trans (by linarith only [p,q,m]),
      u.trans (by linarith only [p])⟩
  have k_ta : Measured D (12288*ε) (ck B.t B.a) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.ta,
      (disp_ck _ _ _).trans (by linarith only [p,t,a]),
      (disp_one D).le.trans (by positivity)⟩
  have k_tb : Measured D (12288*ε) (ck B.t B.b) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.tb,
      (disp_ck _ _ _).trans (by linarith only [p,t,b]),
      (disp_one D).le.trans (by positivity)⟩
  have k_tc : Measured D (12288*ε) (ck B.t B.c) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.tc,
      (disp_ck _ _ _).trans (by linarith only [p,t,c]),
      (disp_one D).le.trans (by positivity)⟩
  have k_te : Measured D (12288*ε) (ck B.t B.e) 1 :=
    ⟨by simpa only [Nat.cast_ofNat] using f.te,
      (disp_ck _ _ _).trans (by linarith only [p,t,e]),
      (disp_one D).le.trans (by positivity)⟩
  have k_move : Measured D (12288*ε) (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1)) :=
    ⟨by simpa only [Nat.cast_ofNat] using f.move,
      (ad_disp B.t B.d1 D).trans (by linarith only [p,t,x]),
      (disp_ck _ _ _).trans (by linarith only [p,w,h])⟩
  have k_bad : Measured D (12288*ε) (ck B.g B.l) (-1) :=
    ⟨by simpa only [Nat.cast_ofNat] using f.bad,
      (disp_ck _ _ _).trans (by linarith only [p,g,l]),
      (disp_neg_one D).le.trans (by positivity)⟩
  have opt : ε ≤ 12288*ε := by linarith only [p]
  refine ⟨⟨a.trans opt,r.trans opt,t.trans opt,y.trans opt,
    k_order.mono (by linarith only [p]),
    k_cycle.mono (by linarith only [p]),
    k_ra.mono (by linarith only [p]),
    k_rb.mono (by linarith only [p]),
    k_cd.mono (by linarith only [p]),
    k_za.mono (by linarith only [p]),
    k_zr,
    k_na.mono (by linarith only [p]),
    k_nb.mono (by linarith only [p]),
    k_tp.mono (by linarith only [p]),
    k_up.mono (by linarith only [p]),
    k_qp.mono (by linarith only [p]),
    k_ta,
    k_tb,
    k_tc,
    k_te,
    k_move,
    k_bad⟩,
    a,r,t,y,k_order,k_cycle,k_ra,k_rb,k_cd,k_za,k_na,k_nb,k_tp,k_up,k_qp⟩

#print axioms input
end
end MIPStar.Connes.Phase3Gap.Point
