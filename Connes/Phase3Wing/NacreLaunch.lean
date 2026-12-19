import Connes.Phase3Wing.Center
import Connes.Phase3Wing.NacreLead
import Connes.Phase3Wing.LacePin

/-! Transport a restricted observation through the selector on the
right. This gives a product mirror for the delayed sign. -/
namespace MIPStar.Connes.Phase3Wing.Nacre
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {a p b t : U d} {u v z : U k}

theorem coupled {X Y : Obs d} {A P Z : M k} (ha : IsStarProjection A)
    (hp : IsStarProjection P) (hz : IsStarProjection Z)
    (ca : Meet T X A Z (12/5*δ)) (cp : Meet T Y P Z (12/5*δ))
    (h : Square.Close (626000*δ) (T*weight (A+P)) T) (n : 0 ≤ δ) :
    Square.Close (2600000*δ) (R (sign hz) (R (sign ha) T)) (R (sign ha) (R (sign hz) T)) := by
  have c := (weight_transfer (active_proj X) (active_proj Y) ha hp ca.key cp.key).trans h
  have l := port ca ha hz
  have r := port cp hp hz
  rw [← seen_sum X 0,← seen_sum Y 0] at c
  obtain ⟨Q,hq,t⟩ := Balance.activate l r (by positivity) hz c
  have y := factor (factor (Graft.near ca ha hz hq t))
  rw [sign_R,sign_R,sign_R,sign_R,Square.Close]
  have j : Square.Close (2600000*δ) _ _ := y.mono (by linarith only [n])
  rw [Square.Close] at j
  convert j using 2
  simp only [Matrix.sub_mul,Matrix.add_mul]
  abel

theorem carry (ma : Step (80*δ) T T a u)
    (hp : Slide T (1250000*δ) a p true)
    (h : Square.Close (2600000*δ) (R z (R u T)) (R u (R z T))) :
    Square.Close (6450160*δ) (L a (R z (T+L p T))) (R u (R z (T-L p T))) := by
  have c := (show Square.Close _ _ _ from ma).add (Twine.odd hp ma)
  rw [← add_L,← sub_eq_add_neg,← show R u (T-L p T) = R u T - R u (L p T) from Matrix.sub_mul _ _ _] at c
  have g := Cross.reverse h (h.L p)
  rw [LR,LR,LR,LR] at g
  have sub (y : U k) (X Y : Rect d k) : R y (X-Y) = R y X - R y Y := Matrix.sub_mul _ _ _
  rw [← sub,← sub,← sub,← sub] at g
  rw [LR]
  exact ((c.R z).trans g).mono (by linarith)

theorem launch (ma : Step (80*δ) T T a u) (mp : Step (80*δ) T T p v)
    (hp : Slide T (1250000*δ) a p true) (hb : Slide T (260000*δ) a b true)
    (h : Square.Close (2600000*δ) (R z (R u T)) (R u (R z T)))
    (e : Square.Close (1024*δ) (L b (T+L p T)) (R z (T+L p T))) (n : 0 ≤ δ) :
    Step (4800000*δ) T T (b*p) z := by
  have g := hb.append hp mp
  have i := dual_add ma (hb.mono (by linarith only [n])) g
  have j := (((i.symm.trans (e.L a)).trans (carry ma hp h)).R u⁻¹).neg
  rw [← R_mul,← R_mul,mul_inv_cancel,R_one,R_one,neg_neg] at j
  rw [add_L,Twine.radd] at e
  have sub (X Y : Rect d k) : R z (X-Y) = R z X - R z Y := Matrix.sub_mul _ _ _
  rw [sub_L,sub] at j
  have y := Cross.reverse e j
  rw [show ∀ X Y : Rect d k, (X+Y)-(X-Y) = Y+Y by intros; abel,
      show ∀ X Y : Rect d k, (X+Y)-(-(X-Y)) = X+X by intros; abel] at y
  rw [Step,L_mul]
  exact doubled y (by linarith only [n])

theorem follow (ma : Step (80*δ) T T a u) (mp : Step (80*δ) T T p v)
    (hp : Slide T (1250000*δ) a p true) (hb : Slide T (260000*δ) a b true)
    (h : Square.Close (2600000*δ) (R z (R u T)) (R u (R z T)))
    (e : Square.Close (1024*δ) (L b (T+L p T)) (R z (T+L p T)))
    (f : Square.Close (1024*δ) (L t (T+L a T)) (R z (T+L a T))) (n : 0 ≤ δ) :
    Square.Close (11200000*δ) (L (b*p) (T+L a T)) (L t (T+L a T)) := by
  have q := launch ma mp hp hb h e n
  have g := hb.append hp mp
  have v := Square.Close.L q a
  rw [LR,← L_mul] at v
  have k := Square.Close.trans (AtVec.symm g) v
  rw [show twist (true ^^ true) (b*p*a) = b*p*a from rfl,L_mul (b*p)] at k
  have d := Square.Close.add q k
  rw [← add_L,← Twine.radd] at d
  exact (d.trans f.symm).mono (by linarith only [n])

#print axioms coupled
#print axioms follow
end
end MIPStar.Connes.Phase3Wing.Nacre
