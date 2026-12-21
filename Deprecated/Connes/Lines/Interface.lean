import Connes.Lines.Interface
import Deprecated.Connes.Move.Scale

/-! Declarations formerly in `Connes.Lines.Interface` that no main theorem uses. -/

/-! FINITE2.md §6. Reconstruction on the larger matrix space. -/
namespace MIPStar.Connes.Lines

open AltPort
noncomputable section

/-- Number of lazy steps for the matching test. -/
def steps : ℕ := 2^111

/-- Repeat the first average 256 times for the matrix unit construction. -/
def total : ℕ := steps * 2^8

/-- Threshold for the two spectral bands after the longer average. -/
def rho : ℝ := (1/2)^252

/-- Gap to one on the discarded interval for the shorter average. -/
def delta : ℝ := ((1/2)^130)^2

/-- Additive tolerance in the contraction-wise smoothing assumption. -/
def err : ℝ := ((1/2)^105)^3

theorem steps_cast : (steps : ℝ) = 2^111 := by simp only [steps,Nat.cast_pow,Nat.cast_ofNat]

theorem total_cast : (total : ℝ) = 2^119 := by
  rw [total,Nat.cast_mul,steps_cast,Nat.cast_pow,Nat.cast_ofNat,← pow_add]

theorem rho_pos : 0 < rho := by unfold rho; positivity
theorem delta_pos : 0 < delta := by unfold delta; positivity
theorem err_pos : 0 < err := by unfold err; positivity
theorem rho_small : rho ≤ 1/1024 := by norm_num [rho]
theorem err_eq : err = (1/2 : ℝ)^315 := by rw [err,← pow_mul]

end
end MIPStar.Connes.Lines
