import Connes.Phase3Small.Spill
import Connes.Phase3Small.WalshBasis

/-! To address Alice's row, invert one coefficient of the order-four
Walsh sum. This makes an exact unitary. A phase reflection on the
corresponding target sector restores the required signs. The sector
is chosen from the three nonzero corners by the leakage estimate. -/
namespace MIPStar.Connes.Phase3Small.Walsh
open Square Matrix Finset
open Win (sign gray)
open Snap (Third)
open Flow (target)
open Shift (start)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    (zG : Gauge g A B C)
variable (g) (x : J) (a : I)

def left (j : J) := pm (sign a j) • L (g.u x j) (start g)
def right (j : J) := pm (sign a j) • R (g.v x j) (g.atC (move j))
def leak (j : J) := left g x a j - right g x a j
def place (j : J) := (g.p 0).E (move j)

theorem permute (f : J → Rect d k) {j m n : J} (h : Third j m n) :
    ∑ z, f z = f j + f m + f n := by
  rw [(by decide : ∀ i j m : J, Third i j m → univ = ({i,j,m} : Finset J)) _ _ _ h,
    sum_insert (by simp [h.1,h.2.2]),sum_insert (by simp [h.2.1]),sum_singleton,add_assoc]

theorem expansion {j m n : J} (h : Third j m n) :
    (2:ℂ) • (target g x a * start g) + (2:ℂ) • (target g x a * start g) =
    start g + left g x a j + left g x a m + left g x a n := by
  have e := (g.p x).expand_apply (gray a) (start g)
  simp only [Obs.E,ch,gray_gray,permute _ h] at e
  rw [← add_smul,show (2:ℂ)+2 = 4 by norm_num]
  exact e.trans (by unfold left; abel)

theorem own (j : J) : place g j * right g x a j = right g x a j := by
  unfold place right R Snap.atC
  rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,((g.p 0).Eproj _).isIdempotentElem.eq]

theorem apart {j m : J} (h : j ≠ m) : place g j * place g m = 0 :=
  (g.p 0).Eorth ((by decide : ∀ i j : J, i ≠ j → move i ≠ move j) _ _ h)

theorem other {j m : J} (h : j ≠ m) : place g j * right g x a m = 0 := by
  rw [← own g x a m,← Matrix.mul_assoc,apart _ h,Matrix.zero_mul]

theorem zero (j : J) : place g j * start g = 0 := by
  unfold start place Snap.atC
  rw [← Matrix.mul_assoc,Obs.Eorth _ ((by decide : ∀ i : J, move i ≠ 0) j),Matrix.zero_mul]

theorem ready {j m n : J} (h : Third j m n)
    (t : size (leak g x a j - place g j * leak g x a j +
      place g j * (leak g x a m + leak g x a n)) ≤ 7/4*A) :
    ∃ u : U d, Square.Close (7/4*A) (u.val * start g) ((2:ℂ) • (target g x a * start g)) := by
  refine ⟨reflect (g.p 0) j * mix (g.p x) a j,?_⟩
  change size (((reflect (g.p 0) j).val * (mix (g.p x) a j).val) * start g - _) ≤ _
  rw [Matrix.mul_assoc,reflect_val,mix_val,Matrix.sub_mul ((2:ℂ) • _),
    Matrix.smul_mul, Matrix.smul_mul]
  change size ((1-(2:ℂ) • place g j)*
    ((2:ℂ) • (target g x a * start g)-left g x a j) - _) ≤ _
  rw [algebra _ _ _ _ _ _ _ _ _ (expansion g x a h) (zero g j)
    (own g x a j) (other g x a h.1) (other g x a h.2.2),size_neg]
  exact t

variable {g}
include zG
theorem small (hx : x ≠ 0) (j : J) : size (leak g x a j) ≤ A := by
  have z := zG.relay x hx j 0
  rw [plus_zero] at z
  exact Square.Close.pm z (sign a j)

theorem alice (hx : x ≠ 0) :
    ∃ u : U d, Square.Close (7/4*A) (u.val * start g) ((2:ℂ) • (target g x a * start g)) := by
  have e := Spill.select ((g.p 0).Eproj (move 0)) ((g.p 0).Eproj (move 1)) ((g.p 0).Eproj (move 2))
    (apart g (j:=1) (m:=0) (by decide)) (apart g (j:=2) (m:=0) (by decide))
    (apart g (j:=2) (m:=1) (by decide))
    (small zG x a hx 0) (small zG x a hx 1) (small zG x a hx 2)
  rcases e with t|t|t
  · exact ready g x a (j:=0) (m:=1) (n:=2) (by decide) t
  · exact ready g x a (j:=1) (m:=0) (n:=2) (by decide) t
  · exact ready g x a (j:=2) (m:=0) (n:=1) (by decide) t

#print axioms alice
end
end MIPStar.Connes.Phase3Small.Walsh
