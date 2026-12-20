import Connes.GapFormal.MarchSpec
import Connes.GapFormal.MeanRoots

/-! costshift.tex. Quadratic charges and mixed counting and uniform averages. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)

variable {ι A X : Type} [Fintype ι] [Fintype A] [Fintype X]

/-- The zero vector has zero energy (sec:freegame). -/
lemma zero : N₂ (0 : ι → ℂ) = 0 := by simp [BridgeJoin.sq]

/-- Distance to zero is the root squared norm (sec:freegame). -/
lemma chord_zero (x : ι → ℂ) : chord x 0 = √(N₂ x) := by rw [chord,sub_zero]

/-- Bound a squared difference by the square of the sum of norms (sec:freegame). -/
lemma diff (x y : ι → ℂ) : N₂ (x-y) ≤ (√(N₂ x)+√(N₂ y))^2 := by
  rw [← chord_sq]
  apply pow_le_pow_left₀ (chord_nn _ _)
  simpa only [chord_symm (0 : ι → ℂ) y,chord_zero] using chord_triangle x 0 y

/-- Pay twice each squared norm for a difference (sec:freegame). -/
lemma double (x y : ι → ℂ) : N₂ (x-y) ≤ 2*N₂ x+2*N₂ y := by
  have k := diff x y
  linarith only [k,sq_nonneg (√(N₂ x)-√(N₂ y)),
    sq_sqrt (sq_nonnegative x),sq_sqrt (sq_nonnegative y)]

/-- Bound a three-term squared difference with the chosen coefficients (sec:freegame). -/
lemma triple (x y z : ι → ℂ) : N₂ (x-y-z) ≤ 4*N₂ x+4*N₂ y+2*N₂ z := by
  linarith only [double x y,double (x-y) z]

/-- Insert an intermediate vector in a squared norm estimate (sec:freegame). -/
lemma split (x y : ι → ℂ) : N₂ x ≤ (√(N₂ (x-y))+√(N₂ y))^2 := by
  have k := chord_triangle x y 0
  rw [chord_zero,chord_zero] at k
  exact (sqrt_le_iff.mp k).2

/-- Apply the triangle inequality with counting measure inside the average (sec:freegame). -/
lemma average (p : Draw X) (f g : X → A → ι → ℂ) :
    √(p.E (fun x => ∑ a, N₂ (f x a))) ≤
    √(p.E (fun x => ∑ a, N₂ (f x a - g x a))) + √(p.E (fun x => ∑ a, N₂ (g x a))) := by
  refine p.triangle (fun _ => sum_nonneg fun _ _ => sq_nonnegative _)
    (fun _ => sum_nonneg fun _ _ => sq_nonnegative _) fun x => ?_
  exact (sqrt_le_iff.mp (Signal.sum_triangle (fun a => sq_nonnegative (f x a - g x a))
    (fun a => sq_nonnegative (g x a)) (fun a => split (f x a) (g x a)))).2

#print axioms triple
#print axioms average
end MIPStar.GapFormal.ScalePrice.Travel
