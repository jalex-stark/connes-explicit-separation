import Connes.GapFormal.WideCollisions

/-! costrank.tex. Subtract the local collision penalty before applying the signed rank bound. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

/-- Use the signed inequality after removing the local collision allowance (sec:directions). -/
lemma adjusted (p : Draw A) (b l w s e : A → ℝ)
    (bp : ∀ i, 0 ≤ b i) (lp : ∀ i, 0 ≤ l i) (ep : ∀ i, 0 ≤ e i)
    (lp' : ∀ i, l i ≤ 1-b i) (sp : ∀ i, s i ≤ 1)
    (k : ∀ i, w i ≤ b i*s i+e i) (g : ∀ i, w i ≤ s i+l i)
    (he : p.E e ≤ 51/1000) (hs : p.E s ≤ Grove.Decode.limit) : signedMean p b l w < 24/100 := by
  have h := average_signed p b l (fun i => w i-e i) s (fun _ => 0) bp lp
    (fun _ => le_rfl) lp' sp (fun i => by linarith only [k i])
    (fun i => by linarith only [g i,ep i]) (by rw [p.const]; norm_num) hs
  have c : p.E b ≤ 1 :=
    (p.mono (fun i => show b i ≤ 1 by linarith only [lp i,lp' i])).trans (p.const 1).le
  unfold signedMean main gamma at h ⊢
  rw [p.sub] at h
  linarith only [h,he,mul_le_mul_of_nonneg_right c (p.nn ep)]

variable (ρ : Reports F)

variable (q : Fintype.card F = 2^18) (h : tariff ρ ≤ fee)
include q h

/-- At low affinity the mean raw signed statistic is less than 0.24 (sec:directions). -/
theorem signed_small (k : (Lns).E (ss ρ) ≤ Grove.Decode.limit) :
    signedMean (Lns) (bs ρ) (ls ρ) (ws ρ) < 24/100 := by
  have w : rawLoss ρ ≤ fee := (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 433/100) (change_nn ρ))).trans h
  refine adjusted _ _ _ _ _ _ (fun i => (r_shape ρ i).bp)
    (fun i => (r_shape ρ i).lp) (fun i => add_nonneg
      (by norm_num [Grove.Raw.err] : 0 ≤ Grove.Raw.err)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sqrt_nonneg _)))
    (fun i => (r_shape ρ i).lu) ?_ ?_ ?_
    (root_price _ _ (d_pos ρ) w (d_bound ρ q)) k
  · intro i
    unfold ss affinity
    linarith only [best_cap (Par) readAt (mode ρ ∘ run i)]
  · exact fun i => alt2 (Par) readAt (mode ρ ∘ run i) (ρ i)
      (by norm_num [Grove.Raw.err]) (small_collision q)
  · exact fun i => alt1 (Par) readAt (mode ρ ∘ run i) (ρ i)


#print axioms adjusted
#print axioms signed_small
end MIPStar.GapFormal.ScalePrice.Wide
