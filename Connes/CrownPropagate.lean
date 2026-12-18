module

public import Connes.CrownCompare

@[expose] public section
/-! FINITE2 §§2 and 8. The H-displacements after each of the nine inverse
actions. The three shears are compressors in the indicated orientation. -/
namespace MIPStar.Connes.Crown.Base

open ConnesSeven ThomGame.Analysis Finset
noncomputable section
variable {d : ℕ} {B : Base d} {X : CMatrix d} {δ s : ℝ}

/-- Uniform bound on the five displacement norms. -/
def Small (B : Base d) (X : CMatrix d) (s : ℝ) := ∀ i, disp (B.H i) X ≤ s

theorem Small.mono {t : ℝ} (h : B.Small X s) (m : s ≤ t) : B.Small X t :=
  fun i => (h i).trans m

theorem Small.pos (h : B.Small X s) : 0 ≤ s := (disp_pos _ _).trans (h 0)

theorem Small.inside (h : B.Small X s) (i : Fin 5) :
    B.Small (act (B.H i)⁻¹ X) (3*s) := by
  intro j
  rw [disp_ad, ad]
  apply (disp_mul _ _ _).trans
  rw [disp_inv]
  linarith only [disp_mul (B.H i) (B.H j) X,h i,h j]

theorem Small.rotate (h : B.Small X s) (g : B.Inputs δ) (hx : matrixOpNorm X ≤ 1) :
    B.Small (act B.r⁻¹ X) (s+4*δ) := by
  have p := g.pos
  have k (i : Fin 5) {y : UnitaryMatrix d} (e : Near (2*δ) y (B.H i)) :
      disp y X ≤ s+4*δ := by linarith only [e.disp hx,h i]
  intro j
  rw [disp_ad]
  fin_cases j
  · exact k 0 ((Near.ad_self.mpr (Near.ck_one.mp g.ra)).mono (by linarith))
  · exact k 1 ((Near.ad_self.mpr (Near.ck_one.mp g.rb)).mono (by linarith))
  · exact k 3 ((Near.refl B.d1).mono (by linarith))
  · exact k 4 (ad_twice g.cycle B.c)
  · change disp (ad B.r (ad B.r⁻¹ B.c)) X ≤ _
    rw [ad_cancel]
    exact (h 2).trans (by linarith)

theorem Small.back (h : B.Small X s) (g : B.Inputs δ) (hx : matrixOpNorm X ≤ 1) :
    B.Small (act B.r X) (s+4*δ) := by
  have p := g.pos
  have k (i : Fin 5) {y : UnitaryMatrix d} (e : Near (2*δ) y (B.H i)) :
      disp y X ≤ s+4*δ := by linarith only [e.disp hx,h i]
  intro j
  rw [← inv_inv B.r, disp_ad]
  fin_cases j
  · exact k 0 ((Near.ad_inv.mp (Near.ad_self.mpr (Near.ck_one.mp g.ra))).symm.mono
      (by linarith))
  · exact k 1 ((Near.ad_inv.mp (Near.ad_self.mpr (Near.ck_one.mp g.rb))).symm.mono
      (by linarith))
  · exact k 4 ((Near.refl B.e).mono (by linarith))
  · change disp (ad B.r⁻¹ (ad B.r B.c)) X ≤ _
    rw [ad_cancel']
    exact (h 2).trans (by linarith)
  · exact k 3 (ad_twice' g.cycle B.c)

theorem Small.shear (h : B.Small X s) (g : B.Inputs δ) (hx : matrixOpNorm X ≤ 1) :
    B.Small (act B.t⁻¹ X) (16*s+2*δ) := by
  have p := h.pos
  have k (i : Fin 5) (e : Near δ (ck B.t (B.H i)) 1) :
      disp (ad B.t (B.H i)) X ≤ 16*s+2*δ := by
    have m := (Near.ad_self.mpr (Near.ck_one.mp e)).disp hx
    linarith only [m, h i,p]
  intro j
  rw [disp_ad]
  fin_cases j
  · exact k 0 g.ta
  · exact k 1 g.tb
  · exact k 2 g.tc
  · change disp (ad B.t B.d1) X ≤ _
    have l : disp (ck B.c B.a) X ≤ 4*s := by
      have a : disp B.c X ≤ s := h 2
      have b : disp B.a X ≤ s := h 0
      linarith only [disp_ck B.c B.a X,a,b]
    have m : disp (ck B.b B.d1) X ≤ 4*s := by
      have a : disp B.b X ≤ s := h 1
      have b : disp B.d1 X ≤ s := h 3
      linarith only [disp_ck B.b B.d1 X,a,b]
    linarith only [g.move.disp hx, disp_ck (ck B.c B.a) (ck B.b B.d1) X,l,m]
  · exact k 4 g.te

/-- Inverse action by any of the nine generators. -/
theorem Small.propagate (h : B.Small X s) (g : B.Inputs δ) (hx : matrixOpNorm X ≤ 1)
    (i : Fin 9) : B.Small (act (B.G i)⁻¹ X) (16*s+128*δ) := by
  have h1 := g.pos
  have h2 := h.pos
  have m (x : UnitaryMatrix d) (Y : CMatrix d) (hy : matrixOpNorm Y ≤ 1) :
      matrixOpNorm (act x Y) ≤ 1 := (act_op _ _).le.trans hy
  fin_cases i
  · exact (h.inside 0).mono (by linarith)
  · exact (h.inside 1).mono (by linarith)
  · exact (h.inside 2).mono (by linarith)
  · exact (h.inside 3).mono (by linarith)
  · exact (h.inside 4).mono (by linarith)
  · exact (h.rotate g hx).mono (by linarith)
  · exact (h.shear g hx).mono (by linarith)
  · change B.Small (act (ad B.r B.t)⁻¹ X) _
    rw [ad, mul_inv_rev, inv_inv, mul_inv_rev, act_mul, act_mul]
    exact (((h.rotate g hx).shear g (m _ _ hx)).back g (m _ _ (m _ _ hx))).mono (by linarith)
  · change B.Small (act (ad B.r⁻¹ B.t)⁻¹ X) _
    rw [ad, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, act_mul, act_mul]
    exact (((h.back g hx).shear g (m _ _ hx)).rotate g (m _ _ (m _ _ hx))).mono (by linarith)

#print axioms Small.propagate

end
end MIPStar.Connes.Crown.Base
