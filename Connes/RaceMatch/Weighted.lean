module

public import Connes.RaceMatch.Heat
public import Connes.RaceMatch.Bill
public import Connes.CapPrice.Weighted

@[expose] public section
/-!
# Expose the actual short channel in CapPrice.weighted

OneMatch prices incorporate a factor of 128 for the long power.
The short radius uses just 9/8 times the original defect. Its
weight and the trace of the discarded vertices are exclusive.
-/
namespace MIPStar.Connes.RaceMatch
open ShortBand (Data discard)
open ThomGame.Analysis ShortPole ShortLine Finset
open Bands (mass mass_pos mass_mono exchange gram subtract)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

open Terminal (Window)
open QuickMatch (Control)
open OneMatch (price base costs greedy covered)

variable {h : ℕ} [NeZero h] {W : Fin h → UnitaryMatrix m} {w : Window} {g : ℝ}

open CapPrice (budget cap)

theorem weighted (hw : Works w g) (P : MatrixScalarGapPartition W g)
    (hne : ∀ i, P.E i ≠ 0) (ht : Control w W) :
    ∃ d : Data m (Fin P.n), d.t.F.toLinearMap = Crown.heat W w.steps ∧ d.budget = budget w := by
  obtain ⟨c,hc,hd,he,hm⟩ := costs P (short hw P hne)
  obtain ⟨M,hM,hcover⟩ := greedy c hd
  have hz := bill hw P hne ht hM he
  let z i j := cap (c i j)
  have z0 (i j) : 0 ≤ z i j := le_min (hc i j) (by norm_num)
  have hcov (i j) (h : 0 < c i j) : OneMatch.Covers z M (i,j) := by
    obtain ⟨f,hf,hf₁,hf₂⟩ := hcover i j h
    exact ⟨f,hf,min_le_min hf₁ le_rfl,hf₂⟩
  let p := price z M w.rho
  let u := fun i => 9/1024 * p i
  let S := univ.filter (fun i => u i ≤ 1/32)
  have bound : (∑ i, u i*mass (P.E i)) ≤ budget w := by
    simp only [u,mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 9/1024)
  have lower (i) : (1/2:ℝ)^256 ≤ u i := by
    have hp : (1/2:ℝ)^128 ≤ w.rho :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hw.wide
    have hs : w.rho ≤ p i := base z0 _
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (hp.trans hs)
      (by norm_num : (0:ℝ) ≤ 9/1024))
  have ok : ∀ i ∈ S, u i ≤ 1/32 := fun _ hi => (mem_filter.mp hi).2
  refine ⟨⟨first hw P hne,second hw P hne,P.orthogonal,P.sum_one,budget w,u,S,lower,ok,
    discard P.E P.projection P.sum_one bound,?_⟩,rfl,rfl⟩
  intro i hi₀ j hj₀
  have hpos : (0:ℝ) ≤ u i := (show (0:ℝ) ≤ (1/2)^256 by positivity).trans (lower _)
  apply band_of_edge hw P hne (hpos.trans (le_max_left ..))
  intro v hv
  have hv' : 0 < v := by
    obtain ⟨b,rfl,_,hb,_⟩ := hv
    exact sub_pos.mpr hb
  have hh : 128*z i j ≤ max (p i) (p j) :=
    covered z0 w.rho_pos.le (hcov _ _ (hv'.trans_le (hm i j v hv)))
  have hk : z i j ≤ 8/9*max (u i) (u j) := by
    have hi := le_max_left (u i) (u j)
    have hj := le_max_right (u i) (u j)
    rcases le_total (p i) (p j) with h|h
    · rw [max_eq_right h] at hh
      change 9/1024 * p j ≤ max (u i) (u j) at hj
      linarith only [hh,hj]
    rw [max_eq_left h] at hh
    change 9/1024 * p i ≤ max (u i) (u j) at hi
    linarith only [hh,hi]
  have hm' := max_le (ok i hi₀) (ok j hj₀)
  have hl : z i j < 1/32 := by linarith only [hk,hm']
  have heq : z i j = c i j :=
    min_eq_left (le_of_not_ge fun h => hl.ne (min_eq_right h))
  rw [heq] at hk
  exact (hm i j v hv).trans hk

end
end MIPStar.Connes.RaceMatch
