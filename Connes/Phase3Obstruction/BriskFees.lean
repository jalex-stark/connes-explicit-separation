import Connes.Phase3Obstruction.SharpFees
import Connes.Phase3Obstruction.CreditInputs
import Connes.Phase3Obstruction.CreditReserve

/-! Use both terms of Thermal.strong_drop at each step.
The two endpoint defects are charged only once. -/
namespace MIPStar.Connes.Phase3Obstruction.Brisk
open AltPort Crown Heat Thermal Finset
set_option maxHeartbeats 820000
set_option maxRecDepth 12000
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d} {f : ℕ → ℝ}
local notation "M" => matrixLazyMarkov U
variable [NeZero d] [NeZero h]

theorem rapid {g ρ : ℝ} (hg : 0 < g) (hp : 0 ≤ ρ) (hu : ρ ≤ 1)
    (he : (g+1)*ρ = g-1)
    (H : ∀ i ≤ n, let Y := heat U i X
                  cost U Y / g ≤ hsNorm (Y - M Y)^2 + (f i)^2) (m : ℕ) :
    (g + 1 + 2*((n-m:ℕ):ℝ))*cost U (heat U n X) ≤
      (g+1)*ρ^(min n m)*cost U X + 2*g*(∑ i ∈ range n, (f i)^2) + g*(f n)^2 := by
  induction n with
  | zero =>
    simp only [heat,pow_zero,Module.End.one_apply,mul_one,zero_tsub,Nat.cast_zero,mul_zero,
      Nat.zero_min,sum_range_zero,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    let Y := heat U n X
    let T := M Y
    have a := ih (fun i hi => H i (by omega))
    have eq : heat U (n+1) X = T := by rw [heat,pow_succ',Module.End.mul_apply]
    have u : cost U Y / g ≤ hsNorm (Y - T)^2 + (f n)^2 := H n (by omega)
    have v := H (n+1) (le_refl _)
    rw [eq] at v
    dsimp only at v
    have step : (g+1)*cost U T ≤ (g-1)*cost U Y + g*((f n)^2+(f (n+1))^2) := by
      unfold T at *
      linarith only [(div_le_iff₀ hg).mp u,(div_le_iff₀ hg).mp v,
        mul_le_mul_of_nonneg_left (strong_drop U Y) hg.le]
    rw [eq,sum_range_succ]
    change (g+1+2*((n-m:ℕ):ℝ))*cost U Y ≤ _ at a
    rcases lt_or_ge n m with hlt | hge
    · rw [min_eq_left hlt.le,Nat.sub_eq_zero_of_le hlt.le,Nat.cast_zero,mul_zero,add_zero] at a
      rw [min_eq_left hlt,Nat.sub_eq_zero_of_le hlt,Nat.cast_zero,pow_succ,mul_zero,add_zero]
      have k := mul_le_mul_of_nonneg_right a hp
      rw [mul_right_comm (g+1) (cost U Y) ρ,he] at k
      have s : 0 ≤ ∑ i ∈ range n, (f i)^2 := sum_nonneg fun _ _ => sq_nonneg _
      have p : 0 ≤ (1-ρ)*(2*g*(∑ i ∈ range n, (f i)^2) + g*(f n)^2) :=
        mul_nonneg (sub_nonneg.mpr hu) (by positivity)
      linarith only [k,step,p]
    · have t : cost U T ≤ cost U Y := by
        unfold T
        linarith only [strong_drop U Y,sq_nonneg (hsNorm (Y-M Y)),
          sq_nonneg (hsNorm (M Y-M (M Y)))]
      rw [min_eq_right hge] at a
      rw [min_eq_right (by omega : m ≤ n+1),Nat.succ_sub hge,Nat.cast_succ]
      linarith only [a,step,t,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) (n-m))]

#print axioms rapid
end MIPStar.Connes.Phase3Obstruction.Brisk
