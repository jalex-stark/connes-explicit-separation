import Deprecated.Connes.Phase3Gap.SashBoard

/-! Pull both signs back to the left, preserving the conditional comparison. -/
namespace MIPStar.Connes.Phase3Gap.Sash
open Square Matrix AltPort Finset Weft
open Mux (Meter coarse_sq)
open Tight (meter slim slim_proj)
open Win (sign)
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {P : Obs d} {Q : Obs k} {ε : ℝ}
  {c : Play n m} {s : Code n m} {x : Fin n} {z : Rule n m}
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

theorem limited {i j r : J} (pos : 0 ≤ ε)
    (h : ∀ a b, sign a i = true → sign a j ≠ sign b r → 32*size (P.P a*T*Q.P b) ≤ ε) :
    Square.Close (4*ε/32) (part P j true*(part P i true*T))
      (part P i true*T*part Q r true) := by
  have card (j : J) (p : Bool) : (univ.filter (fun a => sign a j = p)).card = 2 :=
    (show ∀ j b, (univ.filter (fun a => sign a j = b)).card = 2 by decide) j p
  have cut (j i : J) (v : Bool) :
      (univ.filter (fun a => (sign a j,sign a i) = (v,true))).card ≤ 2 :=
    (show ∀ j i v, (univ.filter (fun a => (sign a j,sign a i) = (v,true))).card ≤ 2 by decide) j i v
  have block (v w : Bool) (e : v ≠ w) :
      size (part P j v*(part P i true*T)*part Q r w) ≤ ε/16 := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    rw [← slim_proj,← slim_proj,← slim_proj,← Matrix.mul_assoc,slim,slim,slim,Nine.both,coarse_sq]
    refine le_trans (sum_le_sum (g:=fun a => if (sign a j,sign a i) = (v,true) then
      2*(ε/32)^2 else 0) ?_) ?_
    · intro a _
      by_cases y : (sign a j,sign a i) = (v,true)
      · simp only [y,if_true,true_and]
        rw [← Finset.sum_filter]
        refine le_trans (sum_le_sum (g:=fun _ => (ε/32)^2) ?_) ?_
        · intro b hb
          obtain ⟨f,g⟩ := Prod.mk.inj y
          have t := h a b g (by rwa [f,(mem_filter.mp hb).2])
          apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
          change size (P.P a*T*Q.P b) ≤ ε/32
          linarith only [t]
        · rw [sum_const,card,nsmul_eq_mul,Nat.cast_ofNat]
      · simp only [y,false_and,if_false,sum_const_zero,le_refl]
    · rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
      have z : ((univ.filter (fun a => (sign a j,sign a i) = (v,true))).card : ℝ) ≤ 2 := by
        exact_mod_cast cut j i v
      exact (mul_le_mul_of_nonneg_right z (by positivity)).trans (le_of_eq (by ring))
  have p := block true false (by decide)
  have q := block false true (by decide)
  rw [Phase3Weft.complement] at p q
  rw [show 4*ε/32 = 2*(ε/16) by ring]
  exact Nine.two_blocks p q

theorem turn (g : valid c s) (u : Weft.Trial (play c s) T ε) (e : s x = some z) :
    size (Phase3Weft.comm (u.P x) (u.P z.row) z.fst z.bit T) ≤ 48*ε/32 := by
  obtain ⟨_,a,b,t,f,h,w,_⟩ := fit c s g e
  have p : Square.Close (17*ε/192) (part (u.P x) z.fst true*T) (T*part (u.Q z.left) z.i true) := by
    apply Branch.mirror true u.pos
    intro i j bad
    exact u.test _ _ a i j (Bool.eq_false_iff.mpr (fun v => bad (f _ _ v)))
  have q : Square.Close (17*ε/192) (part (u.P z.row) z.bit true*T) (T*part (u.Q z.right) z.j true) := by
    apply Branch.mirror true u.pos
    intro i j bad
    exact u.test _ _ t i j (Bool.eq_false_iff.mpr (fun v => bad (h _ _ v)))
  have r : Square.Close (4*ε/32) (part (u.P x) z.snd true * (part (u.P x) z.fst true*T))
      (part (u.P x) z.fst true*T*part (u.Q z.right) z.j true) := by
    apply limited u.pos
    intro i j a' b'
    apply u.test _ _ b i j
    simp [play,e,b,a',w,b']
  have d := Phase3Small.Fletch.left (part_proj _ _ _) (part_proj _ _ _) (part_proj _ _ _)
    (part_proj _ _ _) (part_proj _ _ _) (part_proj _ _ _) p q p r
  exact d.trans (by linarith only [u.pos])

#print axioms limited
#print axioms turn
end
end MIPStar.Connes.Phase3Gap.Sash
