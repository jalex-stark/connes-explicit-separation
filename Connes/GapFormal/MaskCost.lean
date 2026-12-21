import Connes.GapFormal.MaskLaw
import Connes.GapFormal.ActiveTilt

/-! Dinur/paper/costrest.tex eq:inspect. Combine the active loss and the
change of measure in one price on the normalized skip distribution. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample Play
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (a : Active X Y) (S : Play n X Y A B ι κ)
  (q : ℝ) (r : Transfer.Rates) (p : Transfer.Price) (w : X → Y → ℝ)

/-- Payment on one remaining outcome. The skip probability is positive even on pairs that can
only have come from active roles (eq:inspect). -/
def charge (x : X) (y : Y) (u : A) (v : B) :=
  (r.gap*w x y - p.h*((if G.V x y u v then 0 else a.prob x y)*q)) /
    Coin.skip q (a.prob x y)

/-- Dropping the local inspection only increases the shifted payment. The loss term is exact
after integrating out the active coins (eq:inspect). -/
theorem payment_ge (hq : 0 < q) (hu : q ≤ 1) (hw : ∀ x y, 0 ≤ w x y) :
    r.gap*weighted G a S w q - p.h*rejected G a S q ≤
      ∑ b, payment G a S q (charge G a q r p w) b := by
  simp_rw [payment_eq]
  rw [playMean_sum,weighted_eq,rejected,← mean_scale,← mean_scale G S p.h,← mean_sub]
  apply mean_mono
  intro z u v
  rw [mul_left_comm,Finset.mul_sum]
  refine Coin.fund (a.word z) (checks G z u v) (a.word_bounds z) ⟨hq.le,hu⟩
    (fun i => r.gap*w (z i).1 (z i).2)
    (fun i => charge G a q r p w (z i).1 (z i).2 (u i) (v i)) p.h
    (fun _ => mul_nonneg r.gd (hw _ _)) ?_
  intro i
  unfold charge
  exact mul_div_cancel₀ _ (Coin.skip_pos hq (a.word_bounds z i)).ne'

end MIPStar.GapFormal.ScalePrice
