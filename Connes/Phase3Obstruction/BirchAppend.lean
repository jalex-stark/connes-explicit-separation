import Connes.Phase3Obstruction.BirchEarly

/-! Add 27 identity entries to the nine-coordinate test. This divides the
normalized Dirichlet form by four. The recovered regularity estimate
on the original coordinates has twice the energy tolerance. -/
namespace MIPStar.Connes.Phase3Obstruction.Birch
open Crown AltPort Weighted ATCutPad Terminal
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} [NeZero d] (U : Fin 9 → UnitaryMatrix d)
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

def append (U : Fin 9 → UnitaryMatrix d) : Fin (9+27) → UnitaryMatrix d :=
  Fin.append U (fun _ => 1)

omit [NeZero d] in
theorem cost_append (X : CMatrix d) : cost U X = 4*cost (append U) X := by
  have z : disp (1 : UnitaryMatrix d) X = 0 := by
    have h := disp_pow (U 0) 0 X
    rw [pow_zero,Nat.cast_zero,zero_mul] at h
    exact le_antisymm h (disp_pos _ _)
  have t := cost_sum (append U) X
  rw [Fin.sum_univ_add] at t
  simp only [append,Fin.append_left,Fin.append_right,z,zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero,add_zero,cost_sum,Nat.cast_add,Nat.cast_ofNat] at t
  unfold append
  linarith only [t]

omit [NeZero d] in
theorem sqrt_append (X : CMatrix d) : Real.sqrt (cost U X) = 2*Real.sqrt (cost (append U) X) := by
  rw [cost_append,Real.sqrt_mul (by norm_num)]
  norm_num

omit [NeZero d] in
theorem append_pad :
    (fun i => pad d (append U i)) = append (fun i => pad d (U i)) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [append,Fin.append_left]
  · intro j
    simp only [append,Fin.append_right,map_one]

def wide (p : Profile) : Profile := {p with energy := 2*p.energy}

omit [NeZero d] in
theorem recover {A : StarSubalgebra ℂ (CMatrix d)} {p : Profile} (f : 0 ≤ p.factor)
    (h : Regular p (append U) A) : Regular (wide p) U A := by
  constructor
  · intro X hx
    obtain ⟨Y,hy,hz,m⟩ := h.distance X hx
    refine ⟨Y,hy,hz,m.trans ?_⟩
    simp only [wide,sqrt_append U]
    linarith only [mul_nonneg f (Real.sqrt_nonneg (cost (append U) X))]
  · intro X hx hn
    rw [sqrt_append U]
    exact mul_le_mul_of_nonneg_left (h.energy X hx hn) (by norm_num)

#print axioms recover
end
end MIPStar.Connes.Phase3Obstruction.Birch
