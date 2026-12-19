import Connes.Phase3Gap.Pilot
import Connes.Phase3Obstruction.AtlasTest

/-! Separate uniform control of the basic relations from control
used for the long paths through individual generators. -/
namespace MIPStar.Connes.Phase3Gap.Chisel
open AltPort Crown Weighted ConnesSeven FiveSharp Accel Square Crest Point Phase3Obstruction
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
variable {d k : ℕ} {B : Base d} {D : CMatrix d} {Z : Rect d k} {η ε δ β : ℝ}

theorem basic (f : Terms B (fun _ => WeightedNear D β)) (cap : 128*ε ≤ β)
    (a : disp B.a D ≤ ε) (r : disp B.r D ≤ ε) (t : disp B.t D ≤ ε)
    (y : disp B.y D ≤ ε) : Basic B D β := by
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
  have k_order : Measured D β (B.a^19) 1 :=
    ⟨f.order,
      (disp_pow B.a 19 D).trans (by push_cast; linarith only [cap,p,a]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_cycle : Measured D β (B.r^3) 1 :=
    ⟨f.cycle,
      (disp_pow B.r 3 D).trans (by push_cast; linarith only [cap,p,r]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_ra : Measured D β (ck B.r B.a) 1 :=
    ⟨f.ra,
      (disp_ck _ _ _).trans (by linarith only [cap,p,r,a]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_rb : Measured D β (ck B.r B.b) 1 :=
    ⟨f.rb,
      (disp_ck _ _ _).trans (by linarith only [cap,p,r,b]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_cd : Measured D β (ck B.c B.d1) 1 :=
    ⟨f.cd,
      (disp_ck _ _ _).trans (by linarith only [cap,p,c,x]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_za : Measured D β (ck B.z B.a) 1 :=
    ⟨f.za,
      (disp_ck _ _ _).trans (by linarith only [cap,p,z,a]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_zr : Measured D β (ck B.z B.r) 1 :=
    ⟨f.zr,
      (disp_ck _ _ _).trans (by linarith only [cap,p,z,r]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_na : Measured D β (ck (ck B.a B.b) B.a) 1 :=
    ⟨f.na,
      (disp_ck _ _ _).trans (by linarith only [cap,p,n,a]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_nb : Measured D β (ck (ck B.a B.b) B.b) 1 :=
    ⟨f.nb,
      (disp_ck _ _ _).trans (by linarith only [cap,p,n,b]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_tp : Measured D β (ck B.t B.p) 1 :=
    ⟨f.tp,
      (disp_ck _ _ _).trans (by linarith only [cap,p,t,m]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_up : Measured D β (ck B.u B.p) 1 :=
    ⟨f.up,
      (disp_ck _ _ _).trans (by linarith only [cap,p,u,m]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_qp : Measured D β (ck B.q B.p) B.u :=
    ⟨f.qp,
      (disp_ck _ _ _).trans (by linarith only [cap,p,q,m]),
      u.trans (by linarith only [cap,p])⟩
  have k_ta : Measured D β (ck B.t B.a) 1 :=
    ⟨f.ta,
      (disp_ck _ _ _).trans (by linarith only [cap,p,t,a]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_tb : Measured D β (ck B.t B.b) 1 :=
    ⟨f.tb,
      (disp_ck _ _ _).trans (by linarith only [cap,p,t,b]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_tc : Measured D β (ck B.t B.c) 1 :=
    ⟨f.tc,
      (disp_ck _ _ _).trans (by linarith only [cap,p,t,c]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_te : Measured D β (ck B.t B.e) 1 :=
    ⟨f.te,
      (disp_ck _ _ _).trans (by linarith only [cap,p,t,e]),
      (disp_one D).le.trans (by linarith only [cap,p])⟩
  have k_move : Measured D β (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1)) :=
    ⟨f.move,
      (ad_disp B.t B.d1 D).trans (by linarith only [cap,p,t,x]),
      (disp_ck _ _ _).trans (by linarith only [cap,p,w,h])⟩
  have k_bad : Measured D β (ck B.g B.l) (-1) :=
    ⟨f.bad,
      (disp_ck _ _ _).trans (by linarith only [cap,p,g,l]),
      (disp_neg_one D).le.trans (by linarith only [cap,p])⟩
  have pay : ε ≤ β := by linarith only [cap,p]
  exact ⟨a.trans pay,r.trans pay,t.trans pay,y.trans pay,
    k_order,k_cycle,k_ra,k_rb,k_cd,k_za,k_zr,k_na,k_nb,k_tp,k_up,k_qp,
    k_ta,k_tb,k_tc,k_te,k_move,k_bad⟩

#print axioms basic
end
end MIPStar.Connes.Phase3Gap.Chisel
