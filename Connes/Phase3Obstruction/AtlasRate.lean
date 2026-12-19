import Connes.Phase3Obstruction.AtlasFlatBill

/-! Sum the fees for the ten pairs and the eight elementary tests,
as in FareRate. Here the transfer of the flat commutator around
the three-cycle also keeps its own cost. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Central (axisTest centerTest axes corners)
open Positive (lampCost lampCostEq evalLamp)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset ConnesSeven
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {X D : CMatrix d} {B : Base d} {L s x y : ℝ} {p : Prices}

theorem flats (v : Ledger.Shear B D s) (w : Ledger.Motion B D x y) (f : Fine B D p) :
    WeightedNear D p.cd (ck B.c B.d1) 1 ∧
    WeightedNear D (p.cd+2*x) (ck B.c B.e) 1 ∧
    WeightedNear D (p.cd+72*s+54*x+64*y) (ck B.d1 B.e) 1 := by
  have t := ad_move f.cd B.r
  have u := ad_move f.cd B.r⁻¹
  rw [ad_ck] at t
  rw [ad_ck,Base.d1,ad_cancel',disp_inv] at u
  refine ⟨f.cd,?_,?_⟩
  · have h := u.symm.left (ck (ad B.r⁻¹ B.c) B.c)⁻¹
    rw [mul_one,inv_mul_cancel,show (ck (ad B.r⁻¹ B.c) B.c)⁻¹ = ck B.c B.e by
      unfold Base.e ck; group] at h
    exact h.mono (by linarith only [w.r])
  · have d1 : disp B.d1 D ≤ 3*x+4*y := letters w 3
    have c : WeightedNear D (6*(6*s)+3*(x+4*y)+2*disp B.r D) (ad B.r B.d1) B.e :=
      (cycle_fwd v.cycle (dc w)).near
    have m := comm_pair (WeightedNear.refl D B.d1) c
    exact (m.symm.trans t).mono (by linarith only [w.r,d1,ad_disp B.r B.d1 D,xx w,yy w])

def pairRate (p : Prices) (x y α β δ L : ℝ) :=
  11/5 * charge (commute x y α) (commute x y β) (arm x y) (link x y)
    (order p x y) (span x y) δ + 176*L

def plainRate (p : Prices) (x y e L : ℝ) := 11/5*flatMean e (span x y) (order p x y)+176*L

def lampRate (p : Prices) (s x y L : ℝ) :=
  1/262144 * ((2*pairRate p x y p.na p.nb 0 L+pairRate p x y p.nb p.na (p.za+2*x) L+
    2*pairRate p x y p.nb p.na (fromA p x) L+2*pairRate p x y p.na p.nb (fromB p x y) L)+
    (plainRate p x y p.cd L+plainRate p x y (p.cd+2*x) L+
      plainRate p x y (p.cd+72*s+54*x+64*y) L) +
    2*5*(17*(order p x y)^2+17/4*L) +
    31*((17*p.cd^2+17/4*L)+(17*(p.cd+2*x)^2+17/4*L)+(17*(p.cd+72*s+54*x+64*y)^2+17/4*L)))

theorem boundLamp (v : Ledger.Shear B D s) (w : Ledger.Motion B D x y) (f : Fine B D p)
    (r : Fare.Tuned D X L) (q : Fare.RateAt D X L (11/10) 44) :
    lampCost B X ≤ lampRate p s x y L := by
  obtain ⟨cd,ce,de⟩ := flats v w f
  have a (i : Fin 5) : axisTest B i X ≤ 17*(order p x y)^2+17/4*L := r.cheap (orders w f i)
  have g (i j : Fin 5) {e : ℝ} (h : WeightedNear D e (ck (B.H i) (B.H j)) 1) :
      panel B i j X ≤ plainRate p x y e L :=
    flatPanel q (letters w i) (letters w j) (orders w f i) (orders w f j) h
  have b := g 2 3 cd
  have c := g 2 4 ce
  have d := g 3 4 de
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := reps w f
  have m (i j : Fin 5) {α β δ : ℝ} (h : ModelAt B D p x y α β δ i j) :
      panel B i j X ≤ pairRate p x y α β δ L := panelRate q h (letters w i) (letters w j)
  have l : centerTest B 2 3 X ≤ 17*p.cd^2+17/4*L := r.cheap cd
  have k : centerTest B 2 4 X ≤ 17*(p.cd+2*x)^2+17/4*L := r.cheap ce
  have t : centerTest B 3 4 X ≤ 17*(p.cd+72*s+54*x+64*y)^2+17/4*L := r.cheap de
  rw [lampCostEq,evalLamp,lampRate,off,axes,corners]
  linarith only [m 0 1 h1,m 0 2 h2,m 0 3 h3,m 0 4 h4,m 1 2 h5,m 1 3 h6,m 1 4 h7,
    a 0,a 1,a 2,a 3,a 4,b,c,d,l,k,t]

#print axioms boundLamp
end
end MIPStar.Connes.Phase3Obstruction.Atlas
