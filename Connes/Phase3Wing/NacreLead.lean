import Connes.Phase3Wing.NacreField

/-! The two observations force opposite right eigenvalues on the
restricted defect. Conjugating by the sign which exchanges the
selector halves finishes the anticommutation estimate. -/
namespace MIPStar.Connes.Phase3Wing.Nacre
open Matrix AltPort Square Trit Clip Cross Taper
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 32768
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {a p b t : U d} {u v z w : U k}

theorem defect (aa : a*a = 1) (pp : p*p = 1) (h : Foil.LayerCap T δ p a)
    (ma : Step (80*δ) T T a u) (mb : Step (80*δ) T T b v)
    (bp : Slide T (2048*δ) b p false) (ta : Slide T (2048*δ) t a false)
    (ba : Slide T (260000*δ) b a true)
    (eb : Square.Close (1024*δ) (L b (T-L p T)) (R z (T-L p T)))
    (et : Square.Close (1024*δ) (L t (T-L a T)) (R z (T-L a T))) (n : 0 ≤ δ) :
    Square.Close (720000*δ) (odd p a T) (L a (odd p a T)) := by
  have e := (edge_observe pp h mb bp eb).trans (edge_observe_axis p aa ta et).symm
  have f := edge_opposite aa ma p ba
  have g := edge_canonical aa ma p ta
  have k₁ := ((f.symm.trans (e.R u)).trans g).trans e.symm.neg
  have y := edge_close p a (show Square.Close (80*δ) (L b T) (R v T) from mb)
  rw [edge_right] at y
  have j := ((y.symm.trans k₁).trans y.neg).R v⁻¹
  have l (X : Rect d k) : R v⁻¹ (-X) = -(R v⁻¹ X) := Matrix.neg_mul _ _
  rw [l,← R_mul,mul_inv_cancel,R_one] at j
  have m : Square.Close (1440000*δ) (odd p a T + -(L a (odd p a T)))
      (-(odd p a T + -(L a (odd p a T)))) := by
    unfold edge at j
    rw [sub_eq_add_neg] at j
    exact j.mono (by linarith only [n])
  have s := Twine.eq_opp m
  rw [neg_neg] at s
  exact s.mono (by linarith only)

theorem conclude (aa : a*a = 1) (ba : Slide T (260000*δ) b a true)
    (bp : Slide T (2048*δ) b p false)
    (ma : Step (80*δ) T T a u) (mb : Step (80*δ) T T b v) (mp : Step (80*δ) T T p w)
    (h : Square.Close (720000*δ) (odd p a T) (L a (odd p a T))) (n : 0 ≤ δ) :
    Slide T (1250000*δ) a p true := by
  have x := ba.append bp mp
  have y := bp.append ba ma
  have f := ba.append y (mp.comp ma)
  have i := (Twine.even bp mb).add (Twine.even f mb)
  rw [← add_L,← Twine.radd] at i
  have j := (Twine.odd x mb).add (Twine.odd y mb)
  rw [← add_L,← neg_add,← Twine.radd] at j
  let Y := L (a*p) T + L (p*a) T
  let Z := L p T + L (a*(p*a)) T
  have hh : Square.Close (720000*δ) Y Z := by
    unfold Y Z
    simp only [L_mul]
    rw [odd,add_L,← L_mul a a,aa,L_one] at h
    exact h
  have t := ((i.symm.trans (hh.symm.L b)).trans j).R v⁻¹
  have l (X : Rect d k) : R v⁻¹ (-X) = -(R v⁻¹ X) := Matrix.neg_mul _ _
  rw [l,← R_mul,← R_mul,mul_inv_cancel,R_one,R_one] at t
  have q := hh.trans t
  change Square.Close _ (L (a*p) T) (L (-(p*a)) T)
  rw [L_neg]
  exact (Twine.eq_opp q).mono (by linarith only [n])

theorem branch (aa : a*a = 1) (pp : p*p = 1) (h : Foil.LayerCap T δ p a)
    (ma : Step (80*δ) T T a u) (mb : Step (80*δ) T T b v) (mp : Step (80*δ) T T p w)
    (bp : Slide T (2048*δ) b p false) (ta : Slide T (2048*δ) t a false)
    (ba : Slide T (260000*δ) b a true)
    (eb : Square.Close (1024*δ) (L b (T-L p T)) (R z (T-L p T)))
    (et : Square.Close (1024*δ) (L t (T-L a T)) (R z (T-L a T))) (n : 0 ≤ δ) :
    Slide T (1250000*δ) a p true :=
  conclude aa ba bp ma mb mp (defect aa pp h ma mb bp ta ba eb et n) n

#print axioms branch
end
end MIPStar.Connes.Phase3Wing.Nacre
