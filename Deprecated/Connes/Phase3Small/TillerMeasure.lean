import Connes.Phase3Small.CrewGame

/-! Read two signs of a recovered row on the original state.
An exact Gram decomposition replaces a second Naimark dilation. -/
namespace MIPStar.Connes.Phase3Small.Tiller
open Square Matrix Finset AltPort Weft
open Win (sign)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
variable {d k : ℕ} {T X Y Z : Rect d k} {ε h : ℝ}
  {P : Obs d} {g c : J} {C : U d}

theorem partition (R : I → M d) (tot : ∑ a, (R a)ᴴ * R a = 1) (T : Rect d k) :
    size T ^ 2 = ∑ a, size (R a*T)^2 := by
  simp only [Energy.gram,conjTranspose_mul]
  simp_rw [Matrix.mul_assoc Tᴴ (R _ )ᴴ, ← Matrix.mul_assoc (R _)ᴴ (R _) T]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,
    tot, Matrix.one_mul]

theorem combine (e : g ≠ c) (p : 0 ≤ h)
    (q : ∀ a, Square.Close h (Crew.reread g c P C a*X) (Crew.reread g c P C a*Y)) :
    Square.Close (2*h) X Y := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [partition _ (Crew.total e P C)]
  refine le_trans (sum_le_sum (g:=fun _ => h^2) fun a _ => pow_le_pow_left₀ (rectHSNorm_nonneg _ _) ?_ 2) ?_
  · rw [Matrix.mul_sub]; exact q a
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

theorem left (K : Square.Close h X Y) (g c : J) (P : Obs d) (C : U d) (a : I) :
    Square.Close h (Crew.reread g c P C a*X) (Crew.reread g c P C a*Y) := by
  rw [Crew.reread, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  exact ((K.lproj (part_proj P g (sign a g))).left _).lproj (part_proj P c (sign a c))

theorem gate (g c : J) (P : Obs d) (C : U d) (a : I) :
    Crew.reread g c P C a * (P.row g).val = pm (sign a g) • Crew.reread g c P C a := by
  have m : part P g (sign a g) * (P.row g).val = pm (sign a g) • part P g (sign a g) := by
    change part P g _ * P.eval (fun i => pm (sign i g)) = _
    rw [Crew.part_two,Matrix.add_mul,P.at_left,P.at_left,Crew.same,smul_add]
  rw [Crew.reread, Matrix.mul_assoc, m,Matrix.mul_smul]

theorem signal {R : M d} (Q : Obs k) (v : Bits) (t : Bool) (p : 0 ≤ h)
    (q : ∀ b, v b = true → t ≠ sign b 1 → size (R*T*Q.P b) ≤ h) :
    Square.Close (4*h) ((R*(T*Q.pick v))*(Q.row 1).val) (pm t • (R*(T*Q.pick v))) := by
  let Y := R*(T*Q.pick v)
  have hb (b : I) : size ((Y*(Q.row 1).val-pm t • Y)*Q.P b) ≤ 2*h := by
    change size ((Y * Q.eval (fun i => pm (sign i 1)) - pm t • Y)*Q.P b) ≤ _
    rw [Matrix.sub_mul, Matrix.mul_assoc, Q.at_right, Matrix.mul_smul, Matrix.smul_mul]
    have e : 0 ≤ 2*h := by positivity
    by_cases l : t = sign b 1
    · simp [l,size,e]
    have w : size (Y*Q.P b) ≤ h := by
      simp only [Y,Matrix.mul_assoc, Obs.pick, Q.at_right]
      by_cases r : v b = true
      · simp only [bit,r,if_true,one_smul,← Matrix.mul_assoc]
        exact q _ r l
      · simp [bit,r,size,p]
    apply (size_sub_le _ _).trans
    simp only [size,rectHSNorm_smul,pm_norm,one_mul]
    exact (add_le_add w w).trans (by linarith)
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [Energy.cols Q]
  refine le_trans (sum_le_sum (g:=fun _ => (2*h)^2) fun b _ =>
    pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (hb b) 2) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

theorem full {R : M d} (Q : Obs k) (t : Bool) (p : 0 ≤ h)
    (q : ∀ b, t ≠ sign b 1 → size (R*T*Q.P b) ≤ h) :
    Square.Close (4*h) ((R*T)*(Q.row 1).val) (pm t • (R*T)) := by
  have z := signal (T:=T) (R:=R) Q (fun _ => true) t p (fun b _ => q b)
  have v : Q.pick (fun _ => true) = 1 := by
    apply Q.ext
    intro b
    rw [Obs.pick, Q.at_right, Matrix.one_mul]
    simp [bit]
  rw [v, Matrix.mul_one] at z
  exact z

#print axioms combine
#print axioms gate
#print axioms full
end
end MIPStar.Connes.Phase3Small.Tiller
