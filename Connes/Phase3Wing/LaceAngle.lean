import Connes.Phase3Wing.LaceData
import Connes.Phase3Wing.Quanta
import Connes.Phase3Wing.VeinEvidence

/-! Keep the two anticommutator errors separate when combining the
two opposite branches. The third commutator is supplied directly. -/
namespace MIPStar.Connes.Phase3Wing.Lace
open Matrix AltPort Square Trit Clip Cross
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {d k w l : ℕ} {T : Rect d k} {δ η : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {s : Scheme l w}
section
variable {p q r s0 : U d} {V : U k} {τ : ℝ}
theorem product {α β : ℝ} {W : U k} (m : Step (80*δ) T T s0 V) (x : Step (80*δ) T T p W)
    (h : Square.Close (2048*δ) (L q (T+L p T)) (L r (T+L p T)))
    (hp : Slide T α s0 p true) (hq : Slide T β s0 q true) (hr : Slide T (2048*δ) s0 r false)
    : AtVec T (α+β+4416*δ) (q*p) r := by
  have l := Slide.append hq hp x
  have v := Slide.append hr hp x
  rw [show (true ^^ true) = false by decide] at l
  rw [show (false ^^ true) = true by decide] at v
  have y := Refine.dual_add m hq l
  have z := Refine.dual_sub m hr v
  have t := (((y.symm.trans (h.L s0)).trans z).R V⁻¹).neg
  rw [← R_mul,← R_mul,mul_inv_cancel,R_one,R_one,neg_neg] at t
  rw [add_L,add_L] at h
  rw [sub_L,sub_L] at t
  have w := Cross.reverse h t
  rw [show ∀ X Y : Rect d k, (X+Y)-(X-Y) = Y+Y by intros; abel,
      show ∀ X Y : Rect d k, (X+Y)-(-(X-Y)) = X+X by intros; abel] at w
  rw [AtVec,L_mul]
  exact doubled w (by linarith only)

end

variable {p q r x b : Pin w} {m : J} {F : Scene g}
def Law (g : Registers T Q δ) (p q r : Pin w) :=
  AtVec T (49990000*δ) (g.u p * g.u q) (g.u r)

theorem completed {α β : ℝ} (c : g.Branch p q r)
    (hp : Slide T (α*δ) (g.u (F.addr m,0)) (g.u p) true)
    (hq : Slide T (β*δ) (g.u (F.addr m,0)) (g.u q) true)
    (hr : F.Keeps r m) (t : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p))
    (e : α+β ≤ 49980000) :
    Law g p q r ∧ Law g q p r := by
  have a := g.nonneg
  have u := mul_le_mul_of_nonneg_right e a
  have v := product (g.mirrored (F.addr m,0)) (g.mirrored p) c hp hq hr
  exact ⟨(t.trans v).mono (by linarith),v.mono (by linarith)⟩

open Twine (fixed_of_branch compression)
theorem endpoint {α β : ℝ} (c : g.Branch p q r)
    (u : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p))
    (v : AtVec T (2048*δ) (g.u p * g.u r) (g.u r * g.u p))
    (z : AtVec T (2048*δ) (g.u r * g.u x) (g.u x * g.u r))
    (h : AtVec T (2048*δ) (g.u b * g.u x) (g.u x * g.u b))
    (s : Slide T (α*δ) (g.u b) (g.u p) true)
    (m : Slide T (β*δ) (g.u q) (g.u x) true)
    (e : 3*α+3*β ≤ 49900000) :
    Law g q p r := by
  have a := g.nonneg
  have y := fixed_of_branch c (g.involution q)
  have aa := Slide.prepend m (show Slide T (2048*δ) (g.u r) (g.u x) false from z) (g.mirrored r)
  have ee := Slide.append (show Slide T (2048*δ) (g.u p) (g.u q) false from u) (show Slide T (2048*δ) (g.u p) (g.u r) false from v) (g.mirrored r)
  rw [show (true ^^ false) = true by decide] at aa
  rw [show (false ^^ false) = false by decide] at ee
  have l := compression y aa ee (g.mirrored p) (g.mirrored x)
  have i := Quanta.anti (g.involution p) s h (g.mirrored b) (g.mirrored p) (g.mirrored x) l
  have t := product (g.mirrored x) (g.mirrored p) c i (Twine.switch m) z.symm
  have ha : 0 ≤ α*δ := (rectHSNorm_nonneg _ _).trans s
  have hb : 0 ≤ β*δ := (rectHSNorm_nonneg _ _).trans m
  exact t.mono (by linarith only [a,ha,hb,mul_le_mul_of_nonneg_right e a])

#print axioms completed
#print axioms endpoint
end
end MIPStar.Connes.Phase3Wing.Lace
