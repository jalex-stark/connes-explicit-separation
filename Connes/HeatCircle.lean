module

public import Connes.HeatRoot

@[expose] public section
/-! HEAT §2. Compare all nineteen displacements both ways.
Use each adjacent pair except for the wrap, and the nearer end in the other direction. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown Crown.Grid Finset

variable {d : ℕ} (x : UnitaryMatrix d) (X : CMatrix d) {δ : ℝ}

theorem adjacent :
    18*disp x X^2 ≤ 4*∑ n : F, disp (x^n.val) X^2 := by
  let f (n : F) := disp (x^n.val) X^2
  have step : ∀ n : F, n ≠ 18 → (n+1).val = n.val+1 := by decide
  have a (n : F) : disp x X^2 ≤ 2*(f n + f (n+1)) + if n = 18 then disp x X^2 else 0 := by
    unfold f
    by_cases h : n = 18
    · rw [ite_eq_left h]
      linarith only [sq_nonneg (disp (x^n.val) X),sq_nonneg (disp (x^(n+1).val) X)]
    rw [ite_eq_right h,step n h]
    have t := disp_mul (x^(n.val+1)) (x^n.val)⁻¹ X
    rw [show x^(n.val+1)*(x^n.val)⁻¹ = x by rw [pow_succ',mul_inv_cancel_right],disp_inv] at t
    linarith only [pow_le_pow_left₀ (disp_pos _ _) t 2,
      sq_nonneg (disp (x^(n.val+1)) X-disp (x^n.val) X)]
  have s := sum_le_sum (s:=univ) (fun i _ => a i)
  have m : (∑ i, f (i+1)) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight 1) f
  rw [sum_const,card_univ,show Fintype.card F = 19 by decide,nsmul_eq_mul,Nat.cast_ofNat,
    sum_add_distrib,← mul_sum,sum_add_distrib,m] at s
  simp only [sum_ite_eq',mem_univ,ite_true] at s
  change 18*disp x X^2 ≤ 4*∑ i, f i
  linarith only [s]

theorem radius (h : Near δ (x^19) 1) (hx : matrixOpNorm X ≤ 1) (i : F) :
    disp (x^i.val) X ≤ (min i.val (19-i.val):ℕ) * disp x X + 2*δ := by
  rcases le_total i.val (19-i.val) with lo|hi
  · rw [min_eq_left lo]
    linarith only [disp_pow x i.val X,h.pos]
  rw [min_eq_right hi]
  have hb : i.val ≤ 19 := (ZMod.val_lt i).le
  have eq : x^19*(x^(19-i.val))⁻¹ = x^i.val := by
    apply mul_inv_eq_iff_eq_mul.mpr
    rw [← pow_add,Nat.add_sub_of_le hb]
  have e := h.disp hx
  have u := disp_pow x 0 X
  rw [pow_zero,Nat.cast_zero,zero_mul] at u
  have t := disp_mul (x^19) (x^(19-i.val))⁻¹ X
  rw [eq,disp_inv] at t
  linarith only [t,e,u,disp_pow x (19-i.val) X]

theorem total_radius (h : Near δ (x^19) 1) (hx : matrixOpNorm X ≤ 1) :
    (∑ n : F, disp (x^n.val) X^2) ≤ 608*disp x X^2 + 1216*δ^2 := by
  let l (i : F) : ℝ := (min i.val (19-i.val) : ℕ)
  have sum : ∑ i, (l i)^2 = 570 := by unfold l; norm_cast
  have a (i : F) : disp (x^i.val) X^2 ≤ l i^2*((16/15)*disp x X^2) + 64*δ^2 := by
    have t : disp (x^i.val) X ≤ l i * disp x X + 2*δ := radius x X h hx i
    linarith only [pow_le_pow_left₀ (disp_pos _ _) t 2,sq_nonneg (l i * disp x X - 30*δ)]
  have s := sum_le_sum (s:=univ) (fun i _ => a i)
  rw [sum_add_distrib,← sum_mul,sum,sum_const,card_univ,show Fintype.card F = 19 by decide,
    nsmul_eq_mul,Nat.cast_ofNat] at s
  linarith only [s]

#print axioms adjacent
#print axioms total_radius
end MIPStar.Connes.Heat
