import Connes.Phase3Weft.Average

/-! Dilation preserves every entry of the averaged strategy. Transfer
the resulting total squared loss directly to the restricted tests. -/
namespace MIPStar.Connes.Phase3Weft
open Square Matrix AltPort Finset Weft
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 1300000

theorem payload_cost (g : s.Valid c) (u : Weft.Trial (s.board c) T ε)
    (x : Fin l ⊕ Fin t) (y : Fin m) (h : y ∈ c.choices (s.source x)) :
    (∑ a, ∑ b, if c.check (s.source x) y a b then 0 else
      entry s u.P x a T ((u.Q (Fin.castAdd t y)).P b)) ≤ (ε/4)^2 := by
  cases x with
  | inr i => exact row_cost g u i y
  | inl x =>
    apply le_trans (b:=∑ _a : I, ∑ _b : I, (ε/32)^2)
    · refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split
      · exact sq_nonneg _
      · rename_i bad
        have e := u.test _ _ (s.known c x y h) a b
          ((s.compare c x y h a b).trans (Bool.eq_false_iff.mpr bad))
        let z := size ((u.P x).P a*T*(u.Q (Fin.castAdd t y)).P b)
        change (z^2+z^2)/2 ≤ _
        rw [show (z^2+z^2)/2 = z^2 by ring]
        apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
        change z ≤ ε/32
        unfold z
        linarith only [e]
    · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg ε]

theorem total_loss (g : s.Valid c) (u : Weft.Trial (s.board c) T ε)
    (ht : size T = 1) (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) :
    (∑ a, ∑ b, if c.check x y a b then 0 else (balanced g u ht).corr x y a b)
      ≤ (ε/4)^2 := by
  have p := payload_cost g u (s.restore x) y (by rw [g.covers]; exact h)
  rw [g.covers] at p
  simp_rw [balanced_corr]
  exact p

theorem recover (g : s.Valid c) (u : Weft.Trial (s.board c) T ε) (ht : size T = 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (ε/2)) := by
  obtain ⟨D,K,_,_,Y,P,Q,e,hp,hq,r⟩ := Dilate.rectangular (balanced g u ht)
  have p := u.pos
  refine ⟨D,K,Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y h a b mask _ good
  rw [show ε/2/2 = ε/4 by ring]
  apply Square.restricted _ (by positivity) a b mask good
  unfold Energy.Budget
  change (∑ i, ∑ j, if c.check x y i j then 0 else size (P x i*Y*Q y j)^2) ≤ _
  apply le_trans _ (total_loss g u ht x y h)
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact r x y i j

open Crown in
theorem forces {a b : ℕ} (g : s.Valid c) (price : a ≤ b+14)
    (read : ∀ {D K r : ℕ} {Y : Rect D K} {η : ℝ}, Attempt c Y η → size Y = 1 →
      2^a*η ≤ tiny r → Witness (tiny r)) :
    Forces (s.board c) b := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := recover g u ht
  apply read q w
  have p : 2^(b+13)*ε ≤ tiny r :=
    (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))
  have z := u.pos
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) price) (by positivity))
  rw [show b+14 = b+13+1 by omega,pow_succ]
  linarith only [p]

#print axioms forces
#print axioms total_loss
#print axioms recover
end
end MIPStar.Connes.Phase3Weft
