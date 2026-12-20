import Connes.Phase3Obstruction.DawnFlatRate
import Connes.Phase3Obstruction.DawnTerminal

/-! Evaluate the one-sided lamp price with ten panels and five
elementary order tests. The first pair has its own multiplier. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Invoice
open Atlas (Prices Fine letters orders arm link order span fromA fromB flats)
open Slide (charge Certified reps panelRate flatMean flatPanel)
open Central (axisTest)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset ConnesSeven
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
noncomputable section
variable {d : ℕ} {X D : CMatrix d} {B : Base d} {L s x y : ℝ} {p : Prices}

def pairRate (p : Prices) (x y α β δ L : ℝ) :=
  11/5 * charge (Atlas.commute x y α) (Atlas.commute x y β) (Atlas.arm x y) (Atlas.link x y)
    (Atlas.order p x y) (Atlas.span x y) δ + 88*L

def plainRate (p : Prices) (x y e L : ℝ) :=
  11/5*flatMean e (Atlas.span x y) (Atlas.order p x y)+88*L

def lampRate (p : Prices) (s x y L : ℝ) :=
  1/9180900 * (35*pairRate p x y p.na p.nb 0 L+15*pairRate p x y p.nb p.na (p.za+2*x) L+
    30*pairRate p x y p.nb p.na (Atlas.fromA p x) L+30*pairRate p x y p.na p.nb (Atlas.fromB p x y) L+
    37*(plainRate p x y p.cd L+plainRate p x y (p.cd+2*x) L+
      plainRate p x y (p.cd+72*s+54*x+64*y) L) + 449*(17*(Atlas.order p x y)^2+17/4*L))

theorem boundLamp (v : Ledger.Shear B D s) (w : Ledger.Motion B D x y) (f : Fine B D p)
    (r : Fare.Tuned D X L) (q : Fare.RateAt D X L (11/10) 44) :
    lampCost B X ≤ lampRate p s x y L := by
  obtain ⟨cd,ce,de⟩ := Atlas.flats v w f
  have a (i : Fin 5) : axisTest B i X ≤ 17*(Atlas.order p x y)^2+17/4*L := r.cheap (Atlas.orders w f i)
  have g (i j : Fin 5) {e : ℝ} (h : WeightedNear D e (ck (B.H i) (B.H j)) 1) :
      planar B i j X ≤ plainRate p x y e L :=
    Slide.flatPanel q (Atlas.letters w i) (Atlas.letters w j) (Atlas.orders w f i) (Atlas.orders w f j) h
  have b := g 2 3 cd
  have c := g 2 4 ce
  have d := g 3 4 de
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := Slide.reps w f
  have m (i j : Fin 5) {α β δ : ℝ} (h : Certified B D p x y α β δ i j) :
      Dawn.main B i j X ≤ pairRate p x y α β δ L := Slide.panelRate q h (Atlas.letters w i) (Atlas.orders w f i)
  rw [lampCostEq,evalLamp,lampRate,Dawn.bill]
  linarith only [m 0 1 h1,m 0 2 h2,m 0 3 h3,m 0 4 h4,m 1 2 h5,m 1 3 h6,m 1 4 h7,
    a 0,a 1,a 2,a 3,a 4,b,c,d]

#print axioms boundLamp
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Invoice
