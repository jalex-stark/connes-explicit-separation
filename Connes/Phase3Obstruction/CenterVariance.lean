import Connes.Phase3Obstruction.OrientedGap

/-!
The commutator translates the last digit in the section of CrownHeis.
Count only the 18 exact edges on each fibre, so no central order
estimate is needed. Bound the variance by Form.angle on the centered
arrays of SkewGrid.
-/
namespace MIPStar.Connes.Phase3Obstruction.Variance
open AltPort Crown Crown.Grid ConnesSeven Finset
set_option maxHeartbeats 780000
set_option maxRecDepth 12000

theorem centered {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Form E) (f : Array19 E) :
    let y := f - plain (total f)
    49/64*(dot3 b).dot y y ≤
      (dot3 b).dot f (f-P f) + (dot3 b).dot f (f-Q f) := by
  let y := f - plain (total f)
  have hp : P (plain (total f)) = plain (total f) := by
    funext i j k
    rw [P_eval]
    exact avg_const _
  have hq : Q (plain (total f)) = plain (total f) := by
    funext i j k
    rw [Q_eval]
    exact avg_const _
  obtain ⟨r,s⟩ := Skew.common b f (P_proj b) hp
  obtain ⟨u,v⟩ := Skew.common b f (Q_proj b) hq
  have t := Form.angle (P_proj b) (Q_proj b) (Z_proj b) _ (Skew.centered f)
  have a := (dot3 b).square (79/64) y (P y + Q y)
  change 49/64*(dot3 b).dot y y ≤ _
  rw [←s,←v,←r,←u]
  change 49/64*(dot3 b).dot y y ≤ (dot3 b).dot y (y-P y) + (dot3 b).dot y (y-Q y)
  rw [Form.sub' _ y y (P y),Form.sub' _ y y (Q y)]
  rw [Form.add' _ y] at a
  rw [Form.add' _ (f - plain (total f))] at t
  linarith only [t,a]

variable {d : ℕ}

theorem edges (f : F → CMatrix d) (Z : CMatrix d) (r : ℝ)
    (e : ∀ k : F, k ≠ 18 → hsNorm (f (k+1)-f k) = r) :
    18/19*r^2 ≤ 4*avg (fun k => (metric d).dot (f k-Z) (f k-Z)) := by
  let u := fun k => hsNorm (f k-Z)^2
  have step (k : F) : r^2 ≤ 2*u (k+1)+2*u k+(if k=18 then r^2 else 0) := by
    unfold u
    by_cases h : k = 18
    · rw [if_pos h]
      linarith only [sq_nonneg (hsNorm (f (k+1)-Z)),sq_nonneg (hsNorm (f k-Z))]
    rw [if_neg h,←e k h]
    have b := pow_le_pow_left₀ (hsNorm_nonneg _) (triangle (f (k+1)) Z (f k)) 2
    rw [hsNorm_sub_comm Z (f k)] at b
    linarith only [b,sq_nonneg (hsNorm (f (k+1)-Z)-hsNorm (f k-Z))]
  have t := sum_le_sum (s:=univ) (fun k _ => step k)
  have plus : (∑ k, u (k+1)) = ∑ k, u k := Equiv.sum_comp (Equiv.addRight 1) u
  rw [sum_const,card_univ,show Fintype.card F = 19 by decide,nsmul_eq_mul,Nat.cast_ofNat,
    sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,plus] at t
  simp only [sum_ite_eq',mem_univ,if_true] at t
  simp only [metric_self]
  change _ ≤ 4*(1/19*∑ k, u k)
  linarith only [t]

theorem shift (a b : UnitaryMatrix d) (X : CMatrix d) :
    let f := lift19 a b X
    49/64*(18/19*disp (ck a b) X^2) ≤
      4*((dot3 (metric d)).dot f (f-P f) + (dot3 (metric d)).dot f (f-Q f)) := by
  let f := lift19 a b X
  let y := f - plain (total f)
  have t : 18/19*disp (ck a b) X^2 ≤ 4*(dot3 (metric d)).dot y y := by
    rw [dot3_eq,←avg_mul]
    have la {c : ℝ} {g : F → ℝ} (h : ∀ i, c ≤ g i) : c ≤ avg g :=
      (avg_const c).symm.le.trans (avg_mono h)
    apply la
    intro i
    rw [←avg_mul]
    apply la
    intro j
    apply edges (f i j) (total f)
    intro k hk
    have kn : (k+1).val = k.val+1 := by
      have all : ∀ m : F, m ≠ 18 → (m+1).val = m.val+1 := by decide
      exact all k hk
    simp only [f,lift19,section19,kn,pow_succ,←mul_assoc,act_mul]
    rw [←map_sub,←map_sub,←map_sub,act_norm,act_norm,act_norm]
    rfl
  linarith only [t,centered (metric d) f]

#print axioms shift
end MIPStar.Connes.Phase3Obstruction.Variance
