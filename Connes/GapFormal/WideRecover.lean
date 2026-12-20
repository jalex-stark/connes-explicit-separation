import Connes.GapFormal.WideTau

/-! costdirections.tex eq:momentgoal, raw geometry without hashes. -/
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

/-- Pay the raw threshold using quadratic loss and gain at the complementary agreement
(eq:momentgoal). -/
lemma rate {t : ℝ} (p : 0 ≤ t) (b : t ≤ 1/2) :
    fee ≤ 2*t*(edge-t) + θ*κ₀*Grove.Score.gain (1-t) := by
  have k := Grove.Score.rate p b
  unfold Grove.Score.edge Grove.h at k
  unfold edge Grove.Raw.err fee
  unfold θ at k ⊢
  linarith only [b,k]

/-- Every raw report law with low tariff recovers a function legal on all affine lines. The loss
term may be charged to the measured collision and spread (eq:momentgoal). -/
theorem recover (q : Fintype.card F = 2^18) (ρ : Reports F) (h : tariff ρ ≤ fee) :
    ∃ (g : Label F) (v : ℝ), 1/2 ≤ v ∧ v ≤ 1 ∧ v ≤ hit ρ g.val ∧
      fee ≤ loss ρ + θ*κ₀*Grove.Score.gain v := by
  obtain ⟨g,k⟩ := correct q (mode ρ) ((err_avg _).trans_lt (modes ρ q h))
  have a := tau_nn ρ g
  have b := tau_lt ρ g q h k
  refine ⟨g,1-tau ρ g,by linarith only [b],by linarith only [a],hit_tau ρ g,?_⟩
  exact (rate a b.le).trans (add_le_add (quadratic ρ g q) le_rfl)

#print axioms recover
end MIPStar.GapFormal.ScalePrice.Wide
