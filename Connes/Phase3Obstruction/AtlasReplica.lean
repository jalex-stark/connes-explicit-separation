import Connes.Phase3Obstruction.AtlasCore

/-! Use the seven conjugation models of ModelReplica. In each
case the price of changing the first generator is kept explicit. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {B : Base d} {p : Prices} {x y : ℝ}

def fromA (p : Prices) (x : ℝ) := p.za+p.ra+8*x
def fromB (p : Prices) (x y : ℝ) := p.rb+2*arm x y+2*x

def ModelAt (B : Base d) (D : CMatrix d) (p : Prices) (x y α β δ : ℝ) (i j : Fin 5) :=
  Replica D (B.H i) (B.H j) (commute x y α) (commute x y β)
    (arm x y) (link x y) (order p x y) (span x y) δ

theorem fixed {r z : UnitaryMatrix d} {α : ℝ}
    (h : WeightedNear D α (ck r z) 1) :
    WeightedNear D (α+2*disp z D) (ad r z) z := by
  have g := h.right z
  rwa [show ck r z*z=ad r z by unfold ck ad;group,one_mul] at g

theorem reverse {r z : UnitaryMatrix d} {α : ℝ}
    (h : WeightedNear D α (ck r z) 1) :
    WeightedNear D (α+2*disp z D+2*disp r D) (ad r⁻¹ z) z := by
  have g := turnNear (fixed h).symm r⁻¹
  rwa [disp_inv,ad_cancel'] at g

theorem reps (w : Ledger.Motion B D x y) (f : Fine B D p) :
    ModelAt B D p x y p.na p.nb 0 0 1 ∧
    ModelAt B D p x y p.nb p.na (p.za+2*x) 0 2 ∧
    ModelAt B D p x y p.nb p.na (fromA p x) 0 3 ∧
    ModelAt B D p x y p.nb p.na (fromA p x) 0 4 ∧
    ModelAt B D p x y p.na p.nb 0 1 2 ∧
    ModelAt B D p x y p.na p.nb (fromB p x y) 1 3 ∧
    ModelAt B D p x y p.na p.nb (fromB p x y) 1 4 := by
  have q := xx w
  have u := yy w
  have yr : disp B.r⁻¹ D ≤ x := by rw [disp_inv];exact w.r
  have dd : disp (B.y*B.y) D ≤ 2*y := (disp_mul _ _ _).trans (by linarith only [w.y])
  have mul (r s a : UnitaryMatrix d) : ad (r*s) a = ad r (ad s a) := by
    simp only [ad,mul_inv_rev,mul_assoc]
  have ac : WeightedNear D (p.za+2*x) B.a (ad (B.y*B.y) B.b) := by
    rw [show ad (B.y*B.y) B.b = ad B.z B.a by
      simp only [Base.b,Base.z,ad,pow_succ,pow_zero,one_mul,mul_inv_rev,mul_assoc]]
    exact (fixed f.za).symm.mono (by linarith only [w.a])
  have a (r : UnitaryMatrix d) (dr : disp r D ≤ x)
      (v : WeightedNear D (p.ra+4*x) (ad r B.a) B.a) :
      Replica D B.a (ad r B.c) (commute x y p.nb) (commute x y p.na)
        (arm x y) (link x y) (order p x y) (span x y) (fromA p x) := by
    refine ⟨r*(B.y*B.y),_,_,ba w f,(disp_mul _ _ _).trans (by unfold span;linarith only [q,u,dr,dd]),?_,?_⟩
    · rw [mul]
      exact (v.symm.trans (turnNear ac r)).mono (by unfold fromA;linarith only [dr])
    · rw [mul,mul]
      rfl
  have b (r : UnitaryMatrix d) (dr : disp r D ≤ x)
      (v : WeightedNear D (fromB p x y) (ad r B.b) B.b) :
      Replica D B.b (ad r B.c) (commute x y p.na) (commute x y p.nb)
        (arm x y) (link x y) (order p x y) (span x y) (fromB p x y) := by
    refine ⟨r*B.y,_,_,ab w f,(disp_mul _ _ _).trans (by unfold span;linarith only [q,u,dr,w.y]),?_,?_⟩
    · rw [mul]
      exact v.symm
    · rw [mul]
      rfl
  refine ⟨?_,?_,a _ w.r ((fixed f.ra).mono (by linarith only [w.a,q])),
    a _ yr ((reverse f.ra).mono (by linarith only [w.a,w.r])),?_,
    b _ w.r ((fixed f.rb).mono (by unfold fromB;linarith only [db w,q])),
    b _ yr ((reverse f.rb).mono (by unfold fromB;linarith only [db w,w.r]))⟩
  · refine ⟨1,_,_,ab w f,(disp_one D).le.trans (by unfold span;positivity),?_,?_⟩
    · change WeightedNear D 0 B.a (ad 1 B.a)
      simp only [ad,one_mul,inv_one,mul_one]
      exact .refl _ _
    · simp only [ad,one_mul,inv_one,mul_one]; rfl
  · refine ⟨B.y*B.y,_,_,ba w f,dd.trans (by unfold span;linarith only [q,u]),ac,?_⟩
    rw [mul]
    rfl
  · exact ⟨B.y,_,_,ab w f,w.y.trans (by unfold span;linarith only [q,u]),.refl _ _,rfl⟩

#print axioms reps
end
end MIPStar.Connes.Phase3Obstruction.Atlas
