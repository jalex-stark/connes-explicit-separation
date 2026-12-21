import Connes.GapFormal.IntegrateMask
import Connes.GapFormal.MaskCost

/-! Dinur/paper/costrest.tex eq:inspect. All hypotheses of DirectTrial for
the same joint measurement and the correct count moments, conditional
only on the one-position inequality and the indicated question laws. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample Play
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open Connes.Dinur.Transfer Connes.Dinur.Inspect Real

variable {G : Game X Y A B} {a : Active X Y} {c : Inspect.Row} {r : Rates} {p : Price}

section
variable [Nonempty X] [Nonempty Y]

/-- A law for a remaining (skipped) position, its tilt and the local price (eq:inspect). -/
structure Inspected (G : Game X Y A B) (a : Active X Y) (c : Inspect.Row)
    (r : Rates) (p : Price) where
  H : Game X Y A B
  U : ℝ
  w : X → Y → ℝ
  skip : SkipLaw G H a c.q U
  positive : ∀ x y, 0 ≤ w x y
  normalized : avg G w = 1
  variance : avg G (fun x y => (1-w x y)^2) ≤ r.var
  cost : UnitCost H (charge G a c.q r p w) p.t

end

/-- The assumed mass at zero failures ensures a positive inspection probability at most one
(eq:inspect). -/
private lemma pass_bounds (S : Play n X Y A B ι κ) (ht : G.total ≠ 0)
    (hq : 0 < c.q) (hu : c.q ≤ 1) (h : 0.49 ≤ law G a S 0) :
    passed G a S c.q ∈ Set.Ioc (0:ℝ) 1 := by
  have d := law_counts G a S ht
  constructor
  · rw [← law_pass]
    have h₀ : law G a S 0 * c.q^0 ≤ c.pass n (law G a S) :=
      single_le_sum (f:=fun f => law G a S f*c.q^f)
        (fun f hf => mul_nonneg (d.pos f (Nat.le_of_lt_succ (mem_range.mp hf))) (by positivity))
        (show 0 ∈ range (n+1) by simp)
    rw [pow_zero,mul_one] at h₀
    linarith only [h,h₀]
  · exact le_trans (mean_mono G S (g:=fun _ _ _ => 1) fun z u v =>
      (Coin.pass_bounds _ _ _ (a.word_bounds z) ⟨hq.le,hu⟩).2) (playMean_one G S ht).le

/-- Divide the whole cost estimate by the same positive normalizer (eq:inspect). -/
private lemma divide {t v k s d m : ℝ} (hm : 0 < m)
    (h : t*v-k*s ≤ d) : t*(v/m) ≤ k*(s/m)+d/m := by
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hm.le

/-- Derive the direct count test for the given strategy when its zero-failure mass is at least
0.49 (eq:inspect). -/
theorem Inspected.test [Nonempty X] [Nonempty Y]
    (d : Inspected G a c r p) (ht : G.total ≠ 0) (hc : Comparison G) (hn : 0 < n)
    (hq : 0 < c.q) (hu : c.q ≤ 1) (hp : 0 ≤ p.t)
    (S : Play n X Y A B ι κ) (h : 0.49 ≤ law G a S 0) :
    c.Test n n (law G a S) r p := by
  have hq' : c.q ∈ Set.Icc (0:ℝ) 1 := ⟨hq.le,hu⟩
  obtain ⟨hl,hh⟩ := pass_bounds S ht hq hu h
  have e := (payment_ge G a S _ r p d.w hq hu d.positive).trans
    (d.cost.all S d.skip ht hc hq' hp hl)
  have h₁ : 0 < (n:ℝ) := by positivity
  rw [Inspect.Row.Test,law_pass,law_loss]
  refine ⟨⟨weighted G a S d.w c.q/n,
    2*(-passed G a S c.q*log (passed G a S c.q))/n,
    div_nonneg (weighted_nn G a S d.w hq' d.positive) h₁.le,
    div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hl.le) (log_nonpos hl.le hh))) h₁.le,
    ?_,paid_covariance G a S d.w ht hn hq' d.normalized d.variance,
    (mul_div_cancel₀ _ h₁.ne').le⟩⟩
  rw [sub_sub_cancel,← mul_div_assoc p.t]
  exact divide h₁ e

end MIPStar.GapFormal.ScalePrice
