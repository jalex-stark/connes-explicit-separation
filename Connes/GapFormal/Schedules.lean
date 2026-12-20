import Connes.GapFormal.Scale
import Connes.Dinur.Rates

/-! Dinur/paper/correl.tex, eq:update and its integer table.
Feed genuine finite strategies into the existing checked arithmetic certificates. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Block
set_option maxHeartbeats 1200000

variable {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  [Nonempty U] [Nonempty V] (G : Game X Y U V) {δ : ℝ}

/-- An arbitrary certified lower bound for the scaled recurrence bounds the actual finite value,
including strategies with zero all-win probability (eq:update). -/
theorem certified_power {ρ g : ℝ} {A B n : ℕ}
    (cmp : Comparison G) (hq : G.qValue ≤ 1 - δ) (hd : 0 < δ)
    (hc : G.coValue = 1) (mc : Correlation G ρ) (hr : 0 ≤ ρ) (hu : ρ < 1)
    (hb : 0 < B) (hg : 2/(1-ρ) ≤ (A:ℝ)/B) (hn : 0 < n)
    (cert : ∀ x d, Rate.Bounds A B n x d → Monotone x → x 0 = 0 → (M:ℝ) ≤ x 1 → g ≤ x n) :
    (G.pow n).coValue = 1 ∧ (G.pow n).qValue ≤ Real.exp (-(δ*g/1000000)) := by
  refine ⟨perfect_power G hc _, Game.qValue_le _ (Real.exp_pos _).le ?_⟩
  intro ι κ _ _ _ _ S
  by_cases hs : 0 < (G.pow n).winProb S.corr
  · obtain ⟨x,d,b,m,e,a,v⟩ := scaled_process cmp (Connes.Amplify.nonzero_of_perfect G hc)
      hq hd mc hr hu hb hg hn S hs
    have h := (le_div_iff₀ hd).mp ((cert x d b m e a).trans_eq v)
    rw [← Real.log_le_iff_le_exp hs]
    norm_num only [M, Nat.cast_ofNat] at h
    linarith only [h]
  · exact (le_of_not_gt hs).trans (Real.exp_pos _).le

/-- First row of the table following eq:update, now on Game.pow. -/
theorem short_power (cmp : Comparison G) (hq : G.qValue ≤ 1 - δ) (hd : 0 < δ)
    (hc : G.coValue = 1) (mc : Correlation G (79/128)) :
    (G.pow 4920).coValue = 1 ∧
    (G.pow 4920).qValue ≤ Real.exp (-(δ*387612877/1000000)) :=
  certified_power G (A:=256) (B:=49) cmp hq hd hc mc (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by decide) fun _ _ h m _ a => Rate.shortRate h m a

/-- Second row of the table following eq:update, now on Game.pow. -/
theorem full_power (cmp : Comparison G) (hq : G.qValue ≤ 1 - δ) (hd : 0 < δ)
    (hc : G.coValue = 1) (mc : Correlation G (49/64)) :
    (G.pow 6100).coValue = 1 ∧
    (G.pow 6100).qValue ≤ Real.exp (-(δ*341924848/1000000)) :=
  certified_power G (A:=128) (B:=15) cmp hq hd hc mc (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by decide) fun _ _ h m _ a => Rate.fullRate h m a

/-- Convert the 256-block certificate to a lower bound in scaled variables (eq:update). -/
private lemma scale_block {h : ℕ} (hh : 0 < h) {x d : ℕ → ℝ}
    (b : Rate.Bounds 2 1 (256*h) x d) (m : Monotone x) (e : x 0 = 0) :
    35868365 * (h:ℝ) ≤ x (256*h) := by
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  apply (le_div_iff₀ hh').mp
  refine Block.rate (X:=fun i => x i/h) (d:=d) hh (by simp [e])
    (fun i j hij => div_le_div_of_nonneg_right (m hij) hh'.le) ?_
  intro i hi
  obtain ⟨u,v⟩ := b i hi
  rw [Nat.cast_one, Nat.cast_ofNat, mul_one] at v
  constructor
  · refine u.trans_eq ?_
    field_simp
  · refine v.trans_eq ?_
    field_simp

/-- The independent 256-block schedule, for every positive integer block length (eq:update). -/
theorem block_power {h : ℕ} (cmp : Comparison G) (hq : G.qValue ≤ 1 - δ) (hd : 0 < δ)
    (hc : G.coValue = 1) (mc : Correlation G 0) (hh : 0 < h) :
    (G.pow (256*h)).coValue = 1 ∧
    (G.pow (256*h)).qValue ≤ Real.exp (-(δ*(35868365*(h:ℝ))/1000000)) :=
  certified_power G (A:=2) (B:=1) cmp hq hd hc mc le_rfl zero_lt_one
    (by decide) (by norm_num) (by positivity) fun _ _ b m e _ => scale_block hh b m e

#print axioms certified_power
#print axioms short_power
#print axioms full_power
#print axioms block_power
end MIPStar.GapFormal
