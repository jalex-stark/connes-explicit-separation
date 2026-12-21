import Deprecated.Connes.Phase3Gap.BayBoard

/-! The two columns hold the first sign on complementary parts of the
zeroth row. The product of their restricted reflections is unitary even
when the columns themselves do not commute. -/
namespace MIPStar.Connes.Phase3Gap.Bay
open Square Matrix AltPort Finset Weft
open Win (sign)
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {P : Obs d} {Q : Obs k} {ε : ℝ}
  {c : Play n m} {s : Code n m} {x w : Fin n} {y : Fin m} {f : J}
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

theorem test (u : Weft.Trial (play c s) T ε) (x : Fin n) (y : Fin m)
    (h : y ∈ c.choices x) (j : J) :
    Square.Test T (u.P x) (u.Q y) ((play c s).check x y) j (ε/8) := by
  have p := u.pos
  have b : Energy.Budget T (u.P x) (u.Q y) ((play c s).check x y) (ε/8) := by
    unfold Energy.Budget
    apply le_trans (b:=∑ _a : I, ∑ _b : I, (ε/32)^2)
    · refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split
      · exact sq_nonneg _
      · rename_i bad
        have r := u.test _ _ h a b (Bool.eq_false_iff.mpr bad)
        apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
        change size ((u.P x).P a*T*(u.Q y).P b) ≤ ε/32
        linarith only [r]
    · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      exact le_of_eq (by ring)
  exact fun a z mask _ e => Square.restricted b (by positivity) a z mask e

theorem reflect (P : Obs d) (i : J) :
    P.spin (fun a => sign a i) = Clip.reflect (part_proj P i true) := by
  apply Subtype.ext
  have w : part P i true = P.pick (fun a => sign a i) := by simp [part]
  change (P.spin _).val = 1-(part P i true+part P i true)
  rw [Obs.spin_bits,w,← P.pick_not (fun a => sign a i)]
  abel

end
end MIPStar.Connes.Phase3Gap.Bay
