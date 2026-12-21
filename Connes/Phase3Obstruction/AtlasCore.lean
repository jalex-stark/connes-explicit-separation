import Connes.Phase3Obstruction.AtlasMoments

/-! Supply the two oriented sections directly from seven measured prices.
A repeated conjugation uses only the displacement of its conjugator. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel Finset
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

structure Prices where
  order : ℝ
  za : ℝ
  ra : ℝ
  rb : ℝ
  na : ℝ
  nb : ℝ
  cd : ℝ

structure Fine {d : ℕ} (B : Base d) (D : CMatrix d) (p : Prices) : Prop where
  order : WeightedNear D p.order (B.a^19) 1
  za : WeightedNear D p.za (ck B.z B.a) 1
  ra : WeightedNear D p.ra (ck B.r B.a) 1
  rb : WeightedNear D p.rb (ck B.r B.b) 1
  na : WeightedNear D p.na (ck (ck B.a B.b) B.a) 1
  nb : WeightedNear D p.nb (ck (ck B.a B.b) B.b) 1
  cd : WeightedNear D p.cd (ck B.c B.d1) 1

def arm (x y : ℝ) := x+2*y
def link (x y : ℝ) := 4*x+4*y
def span (x y : ℝ) := 3*x+4*y
def commute (x y a : ℝ) := a+4*link x y+2*arm x y
def order (p : Prices) (x y : ℝ) := p.order+2*x+4*y

variable {d : ℕ} {D : CMatrix d} {B : Base d} {p : Prices} {x y : ℝ}
  (w : Ledger.Motion B D x y) (f : Fine B D p)

section
include w
theorem xx : 0 ≤ x := (disp_pos _ _).trans w.a
theorem yy : 0 ≤ y := (disp_pos _ _).trans w.y
theorem db : disp B.b D ≤ arm x y :=
  (ad_disp _ _ _).trans (by unfold arm;linarith only [w.y,w.a])
theorem dc : disp B.c D ≤ x+4*y :=
  (ad_disp _ _ _).trans (by have g := db w;unfold arm at g;linarith only [w.y,g])
theorem dp : disp (ck B.a B.b) D ≤ link x y :=
  (disp_ck _ _ _).trans (by have g := db w;unfold arm at g;unfold link;linarith only [g,w.a])

theorem letters (i : Fin 5) : disp (B.H i) D ≤ span x y := by
  have t : 0 ≤ x := xx w
  have u : 0 ≤ y := yy w
  have a := db w
  unfold arm at a
  unfold span
  fin_cases i
  · exact w.a.trans (by linarith)
  · exact a.trans (by linarith)
  · exact (dc w).trans (by linarith)
  · exact (ad_disp B.r B.c D).trans (by linarith only [w.r,dc w])
  · exact (ad_disp B.r⁻¹ B.c D).trans (by rw [disp_inv];linarith only [w.r,dc w])

include f

theorem orders (i : Fin 5) : WeightedNear D (order p x y) ((B.H i)^19) 1 := by
  have b := ad_move f.order B.y
  rw [ad_pow] at b
  have c := ad_move b B.y
  rw [ad_pow] at c
  have d1 := ad_move c B.r
  have e := ad_move c B.r⁻¹
  rw [ad_pow] at d1
  rw [ad_pow,disp_inv] at e
  unfold order
  fin_cases i
  · exact f.order.mono (by linarith only [xx w,yy w])
  · exact b.mono (by linarith only [xx w,yy w,w.y])
  · exact c.mono (by linarith only [xx w,w.y])
  · exact d1.mono (by linarith only [w.y,w.r])
  · exact e.mono (by linarith only [w.y,w.r])

theorem ab :
    Section D B.a B.b (commute x y p.na) (commute x y p.nb) (arm x y) (link x y) (order p x y) := by
  have a : disp B.a D ≤ arm x y := by unfold arm;linarith only [w.a,yy w]
  refine ⟨a,db w,dp w,orders w f 0,orders w f 1,?_,?_⟩
  · exact f.na.ck_one.mono (by unfold commute;linarith only [disp_mul B.a (ck B.a B.b) D,a,dp w,disp_pos (ck B.a B.b) D])
  · exact f.nb.ck_one.mono (by unfold commute;linarith only [disp_mul B.b (ck B.a B.b) D,db w,dp w,disp_pos (ck B.a B.b) D])

theorem ba :
    Section D B.b B.a (commute x y p.nb) (commute x y p.na) (arm x y) (link x y) (order p x y) := by
  have a : disp B.a D ≤ arm x y := by unfold arm;linarith only [w.a,yy w]
  have d : disp (ck B.b B.a) D ≤ link x y := by
    rw [show ck B.b B.a = (ck B.a B.b)⁻¹ by unfold ck;group,disp_inv]
    exact dp w
  refine ⟨db w,a,d,orders w f 1,orders w f 0,?_,?_⟩
  · have g := invert_left f.nb
    rw [show (ck B.a B.b)⁻¹ = ck B.b B.a by unfold ck;group] at g
    exact g.ck_one.mono (by unfold commute;linarith only [disp_mul B.b (ck B.b B.a) D,db w,d,dp w])
  · have g := invert_left f.na
    rw [show (ck B.a B.b)⁻¹ = ck B.b B.a by unfold ck;group] at g
    exact g.ck_one.mono (by unfold commute;linarith only [disp_mul B.a (ck B.b B.a) D,a,d,dp w])
end

#print axioms ab
#print axioms ba
end
end MIPStar.Connes.Phase3Obstruction.Atlas
