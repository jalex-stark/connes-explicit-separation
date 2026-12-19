import Connes.Phase3Gap.BranchBoard

/-! Mismatches between distinct coordinates and a conditional comparison. -/
namespace MIPStar.Connes.Phase3Gap.Branch
open Square Matrix AltPort Finset Weft
open Mux (Meter coarse_sq)
open Tight (meter slim slim_proj)
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {P R : Obs d} {Q : Obs k} {ε : ℝ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

theorem mismatch {i j : J} (v w : Bool) (e : v ≠ w)
    (h : ∀ a q, sign a i ≠ sign q j → 32*size (P.P a*T*Q.P q) ≤ ε) :
    size ((slim P i).P v*T*(slim Q j).P w)^2 ≤ (ε/16)^2 := by
  have card (j : J) (b : Bool) : (univ.filter (fun a => sign a j = b)).card = 2 :=
    (show ∀ j b, (univ.filter (fun a => sign a j = b)).card = 2 by decide) j b
  rw [slim,slim,coarse_sq]
  refine le_trans (sum_le_sum (g:=fun a => if sign a i = v then 2*(ε/32)^2 else 0) ?_) ?_
  · intro a _
    by_cases z : sign a i = v
    · simp only [z,if_true,true_and]
      rw [← Finset.sum_filter]
      refine le_trans (sum_le_sum (g:=fun _ => (ε/32)^2) ?_) ?_
      · intro b hb
        have f := h a b (by rwa [z,(mem_filter.mp hb).2])
        apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
        change size (P.P a*T*Q.P b) ≤ ε/32
        linarith only [f]
      · rw [sum_const,card,nsmul_eq_mul,Nat.cast_ofNat]
    · simp [z]
  · rw [← Finset.sum_filter,sum_const,card,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

theorem mirror {i j : J} (p : Bool) (pos : 0 ≤ ε)
    (h : ∀ a q, sign a i ≠ sign q j → 32*size (P.P a*T*Q.P q) ≤ ε) :
    size (part P i p*T - T*part Q j p) ≤ 17*ε/192 := by
  rw [← slim_proj,← slim_proj]
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [split_norm]
  have u := mismatch p (!p) (by cases p <;> decide) h
  have v := mismatch (!p) p (by cases p <;> decide) h
  linarith only [u,v,sq_nonneg ε]

theorem restricted {i j : J} (pos : 0 ≤ ε)
    (h : ∀ a b, sign b i = true → sign a j ≠ sign b j → 32*size (P.P a*T*Q.P b) ≤ ε) :
    Square.Close (4*ε/32) (part P j true*(T*part Q i true))
      (T*part Q i true*part Q j true) := by
  have card (j : J) (p : Bool) : (univ.filter (fun a => sign a j = p)).card = 2 :=
    (show ∀ j b, (univ.filter (fun a => sign a j = b)).card = 2 by decide) j p
  have cut (j i : J) (v : Bool) :
      (univ.filter (fun b => (sign b i,sign b j) = (true,v))).card ≤ 2 :=
    (show ∀ j i v, (univ.filter (fun b => (sign b i,sign b j) = (true,v))).card ≤ 2 by decide) j i v
  have block (v w : Bool) (e : v ≠ w) :
      size (part P j v*(T*part Q i true)*part Q j w) ≤ ε/16 := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    rw [← slim_proj,← slim_proj,← slim_proj,← Matrix.mul_assoc,Matrix.mul_assoc _ _
      ((slim Q j).P w),slim,slim,slim,Nine.both,coarse_sq]
    refine le_trans (sum_le_sum (g:=fun a => if sign a j = v then 2*(ε/32)^2 else 0) ?_) ?_
    · intro a _
      by_cases z : sign a j = v
      · simp only [z,if_true,true_and]
        rw [← Finset.sum_filter]
        refine le_trans (sum_le_sum (g:=fun _ => (ε/32)^2) ?_) ?_
        · intro b hb
          obtain ⟨f,g⟩ := Prod.mk.inj (mem_filter.mp hb).2
          have t := h a b f (by rwa [z,g])
          apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
          change size (P.P a*T*Q.P b) ≤ ε/32
          linarith only [t]
        · rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast cut j i w) (sq_nonneg _)
      · simp [z]
    · rw [← Finset.sum_filter,sum_const,card,nsmul_eq_mul,Nat.cast_ofNat]
      exact le_of_eq (by ring)
  have p := block true false (by decide)
  have q := block false true (by decide)
  rw [Phase3Weft.complement] at p q
  rw [show 4*ε/32 = 2*(ε/16) by ring]
  exact Nine.two_blocks p q

#print axioms mirror
#print axioms restricted
end
end MIPStar.Connes.Phase3Gap.Branch
