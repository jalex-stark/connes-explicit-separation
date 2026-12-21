import Deprecated.Connes.PinSide.Calibration
import Deprecated.Connes.PinScore.Read
import Deprecated.Connes.PinScore.ReverseBase
import Deprecated.Connes.PinScore.OldTest
import Deprecated.Connes.PinScore.Rows
import Deprecated.Connes.PinScore.BookBase
import Deprecated.Connes.PinScore.Operators
import LeanMipstar.Game.Projective

/-! The synchronous strategy attains the exact minimum despite asymmetry of the board. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open EventScore (Right corr_dot corr_l corr_r)
open BinaryScore (bits dprod dprod_swap)
open SyncScore (event Model agree symmetry)
open PinScore
open BinaryScore (cost)

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Right (Fin l) (Fin w) J) (Right (Fin l) (Fin w) J) Bool Bool H)
    (hs : ∀ z a b, a ≠ b → S.corr z z a b = 0)

variable (hc : ∀ x i j, i ≠ j → S.corr (event x i) (event x j) true true = 0)
    (hz : ∀ x, ∑ i, S.corr (event x i) (event x i) true true = 1)

variable (s : Scheme l w)
    (hd : ∀ x y i b, (spec s).played.w x y ≠ 0 → (spec s).played.V x y i b = false →
      S.corr (event x i) (.inl y) true ((bits rfl).symm b) = 0)

variable [NeZero l] (e : Fin l → Fin w)
include hs hc hz hd in
theorem exact_item (d : Draw l w) (h : d ∈ draws s) :
    item s e (reduce S).corr d = 2 := by
  obtain ⟨i,t⟩ := d
  have ht : t ∈ (s i).tests := (mem_draws s _).mp h
  have hk := conditioned S hs i _ (key_zero S hs s hd i)
  have hq := conditioned S hs i _ (tag_zero S hs s hd i ht)
  have hf := symmetry _ (synchronized S hs) (yes (s i).key) (row i)
    (opp (s i).key.2) 0
  have hf' := symmetry _ (synchronized S hs) (yes t) (row i) (opp t.2) 0
  have hu : (reduce S).corr (.inl (e i)) (row i) 0 1 +
      (reduce S).corr (.inl (e i)) (row i) 1 1 = 1 - prob S i 0 := by
    rw [symmetry _ (synchronized S hs) (.inl (e i)) _ 0 1,
        symmetry _ (synchronized S hs) (.inl (e i)) _ 1 1,unmarked S hs]
  simp only [item,reversed S hs,hit,PinScore.label,detail,pair_pin S hs,pivot S hs hc hz s hd i ht,
    hu,PinScore.diagonal S hs,hf,hf',hk,hq]
  ring

theorem attainable (hr : Ready s) (he : Free s e) (hm : Model (spec s).played (bits rfl)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (T : CoStrategy (Slot l w) (Slot l w) Bit Bit H),
      cost (board s e) T.corr = 2 * ((draws s).length : ℝ) := by
  obtain ⟨H',_,_,_,T,ht,he',hc',hz'⟩ := hm
  refine ⟨H',inferInstance,inferInstance,inferInstance,reduce T,?_⟩
  rw [book s e _ hr he]
  have k : (draws s).map (item s e (reduce T).corr) =
      (draws s).map (fun _ => (2 : ℝ)) := by
    exact List.map_congr_left (exact_item T ht hc' hz' s he' e)
  rw [k]
  simp [List.map_const',mul_comm]

end MIPStar.Connes.PinSide
