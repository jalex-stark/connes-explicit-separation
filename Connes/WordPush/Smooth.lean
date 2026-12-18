module

public import Connes.WordPush.Words
public import Connes.ThermalReady
public import Connes.TerminalProfile
public import Connes.GyzInterface

@[expose] public section
/-!
# Short smoothing after each letter

Repeated smoothing resets generator displacements to the original
channel tolerance. The total price is linear in the word length.
-/
namespace MIPStar.Connes.WordPush

open Crown ThomGame.Analysis
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X Y Z : CMatrix d} {r e : ℝ}

open Terminal (Regular Profile)
variable {β : ℝ} {H : Fin 5 → UnitaryMatrix d} {G : Fin 9 → UnitaryMatrix d}
variable {p : Profile} {A B : StarSubalgebra ℂ (CMatrix d)}

theorem smooth [NeZero h] (g : Thermal.Ready U β) (hx : matrixOpNorm X ≤ 1)
    (hr : 0 ≤ r) (hs : 4*(h:ℝ) ≤ r^2) :
    ∃ Y, matrixOpNorm Y ≤ 1 ∧
      hsNorm (X-Y) ≤ 256 * Real.sqrt (cost U X) + β ∧
      ∀ i, disp (U i) Y ≤ r*β := by
  obtain ⟨F,hf,_,c⟩ := g
  have hd := c.distance _ hx
  rw [Thermal.coefficient,←cost_egy] at hd
  refine ⟨F X,(matrixUCP_matrixOpNorm_le F hf X).trans hx,hd,fun i => ?_⟩
  refine (disp_le_sqrt U _ i hr hs).trans (mul_le_mul_of_nonneg_left ?_ hr)
  rw [cost_egy]
  exact c.energy _ hx

def Push (H : Fin 5 → UnitaryMatrix d) (G : Fin 9 → UnitaryMatrix d) (β : ℝ) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → (∀ i, disp (H i) X ≤ 5*β) →
    ∀ j i, disp (H i) (act (G j)⁻¹ X) ≤ 81*β

theorem push (g : Thermal.Ready H β) (hc : Push H G β)
    (hx : matrixOpNorm X ≤ 1) (w : List (Fin 9)) :
    ∃ Y, matrixOpNorm Y ≤ 1 ∧
      hsNorm (act (word G w) X-Y) ≤
        256 * Real.sqrt (cost H X) + (1+10369*w.length)*β ∧
      ∀ i, disp (H i) Y ≤ 5*β := by
  induction w with
  | nil =>
    simpa only [nil,act_one,List.length_nil,Nat.cast_zero,mul_zero,add_zero,one_mul] using
      smooth g hx (show (0:ℝ) ≤ 5 by norm_num) (by norm_num)
  | cons j w ih =>
    obtain ⟨Y,hy,hd,h⟩ := ih
    have ht := cost_sup H _ (hc Y hy h j)
    obtain ⟨Z,hz,he,hsmall⟩ := smooth g
      ((act_op (G j)⁻¹ Y).le.trans hy) (show (0:ℝ) ≤ 5 by norm_num) (by norm_num)
    refine ⟨Z,hz,?_,hsmall⟩
    rw [cons,act_mul,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (triangle _ (act (G j)⁻¹ Y) _).trans ?_
    rw [←map_sub,act_norm]
    linarith only [hd,ht,he]

theorem word_bound (g : Thermal.Ready G β) (v : Regular p G B)
    (hx : X ∈ B) (hn : matrixOpNorm X ≤ 1) (w : List (Fin 9)) :
    disp (word G w) X ≤ 512*p.energy + (2+6*w.length)*β := by
  obtain ⟨Y,_,hd,h⟩ := smooth g hn (show (0:ℝ) ≤ 6 by norm_num) (by norm_num)
  have hh := word_disp h w
  linarith only [disp_change (word G w) X Y, hh,hd,v.energy X hx hn]

end
end MIPStar.Connes.WordPush
