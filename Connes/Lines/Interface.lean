module

public import Connes.Move.Scale
public import Connes.Twins.Interface
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2.md §6. Reconstruction on the larger matrix space. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis
noncomputable section

/-- Target form of (20), with the original trace denominator d. -/
def Statement : Prop :=
  ∀ {d m h : ℕ} [NeZero d] [NeZero m] [NeZero h]
    (W : Fin (h+h) → UnitaryMatrix m) (P : MatrixScalarGapPartition W ((1/2:ℝ)^70)),
    (∀ i, P.E i ≠ 0) → m ≤ 3*d → Twins.NormalSmooth W →
      ∃ D, Move.Recovered (h := h) d W D

/-- Number of lazy steps for the matching test. -/
def steps : ℕ := 2^111

/-- Repeat the first average 256 times for the matrix unit construction. -/
def total : ℕ := steps * 2^8

/-- The scalar gap of each nonzero corner after pruning. -/
def gap : ℝ := (1/2)^70

/-- Threshold for the two spectral bands after the longer average. -/
def rho : ℝ := (1/2)^252

/-- Gap to one on the discarded interval for the shorter average. -/
def delta : ℝ := ((1/2)^130)^2

/-- Additive tolerance in the contraction-wise smoothing assumption. -/
def err : ℝ := ((1/2)^105)^3

theorem steps_cast : (steps : ℝ) = 2^111 := by simp only [steps,Nat.cast_pow,Nat.cast_ofNat]

private theorem total_pow : total = 2^119 := by decide +kernel

private theorem cast_pow_two (n : ℕ) : ((2^n : ℕ) : ℝ) = 2^n := by
  simp only [Nat.cast_pow, Nat.cast_ofNat]

theorem total_cast : (total : ℝ) = 2^119 :=
  (congrArg (fun n : ℕ => (n : ℝ)) total_pow).trans (cast_pow_two 119)

theorem rho_pos : 0 < rho := by unfold rho; positivity
theorem delta_pos : 0 < delta := by unfold delta; positivity
theorem err_pos : 0 < err := by unfold err; positivity
theorem rho_small : rho ≤ 1/1024 := by norm_num [rho]
theorem err_eq : err = (1/2 : ℝ)^315 := by rw [err,← pow_mul]

end
end MIPStar.Connes.Lines
