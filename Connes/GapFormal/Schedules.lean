import Connes.GapFormal.FactorSchedule

/-! Dinur/paper/correl.tex, eq:update. Use the independent-factor schedule
on a constant family, then rescale the 256-block certificate. -/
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
    (G.pow n).coValue = 1 ∧ (G.pow n).qValue ≤ Real.exp (-(δ*g/1000000)) :=
  Independent.certified_product (fun _ : Fin n => G) (fun _ => cmp) (fun _ => mc)
    hr hu hd (fun _ => hq) (fun _ => hc) hb hg hn cert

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
end MIPStar.GapFormal
