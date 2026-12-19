import Connes.Phase3Gap.ForkMotion
import Connes.Phase3Gap.BayMotion
import Connes.Phase3Small.FernDual

/-! Pull both signs back to the left, preserving the conditional comparison. -/
namespace MIPStar.Connes.Phase3Gap.Fork
open Square Matrix AltPort Finset Weft
open Mux (Meter coarse_sq)
open Tight (meter slim slim_proj)
open Win (sign)
open Bay
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {P : Obs d} {Q : Obs k} {ε : ℝ}
  {c : Play n m} {s : Bay.Code n m} {x : Fin n} {z : Bay.Rule n m}
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

theorem limited {i j r : J} (ne : i ≠ j) (pos : 0 ≤ ε)
    (h : ∀ a b, sign a i = true → sign a j ≠ sign b r → 32*size (P.P a*T*Q.P b) ≤ ε) :
    Square.Close (2*ε/32) (part P j true*(part P i true*T))
      (part P i true*T*part Q r true) := by
  have card (j : J) (p : Bool) : (univ.filter (fun a => sign a j = p)).card = 2 :=
    (show ∀ j b, (univ.filter (fun a => sign a j = b)).card = 2 by decide) j p
  have cut (v : Bool) :
      (univ.filter (fun a => (sign a j,sign a i) = (v,true))).card = 1 :=
    (show ∀ j i v, i ≠ j → (univ.filter (fun a => (sign a j,sign a i) = (v,true))).card = 1 by decide) j i v ne
  have block (v w : Bool) (e : v ≠ w) :
      size (part P j v*(part P i true*T)*part Q r w)^2 ≤ 2*(ε/32)^2 := by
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
    · rw [← Finset.sum_filter,sum_const,cut,nsmul_eq_mul,Nat.cast_one,one_mul]
  have p := block true false (by decide)
  have q := block false true (by decide)
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [← slim_proj P j true,← slim_proj Q r true,split_norm]
  simp only [slim_proj,Bool.not_true]
  linarith only [p,q]

theorem motion (g : valid c s) (u : Weft.Trial (play c s) T ε) (e : s x = some z) :
    ∃ W : U k, Step (58*ε/96) T T (Clip.reflect (part_proj (u.P x) z.fst true)) W := by
  obtain ⟨_,a,_,_,f,_⟩ := fit c s g e
  unfold anchor at f
  cases ep : z.extra with
  | none =>
    simp only [ep] at f
    refine ⟨(u.Q z.left).spin (fun b => sign b z.i),?_⟩
    rw [← reflect]
    have t := (test u x z.left a z.fst).signs (fun i => sign i z.fst)
      (fun b => sign b z.i) (fun _ _ v => v) f
    exact t.mono (by linarith only [u.pos])
  | some r =>
    rcases r with ⟨y,w⟩
    simp only [ep] at f
    exact move u f.1 f.2

theorem turn (g : valid c s) (u : Weft.Trial (play c s) T ε) (e : s x = some z) :
    size (Phase3Weft.comm (u.P x) (u.P z.row) z.fst z.bit T) ≤ 31*ε/32 := by
  obtain ⟨ne,_,b,t,_,h,w,_⟩ := fit c s g e
  obtain ⟨W,v⟩ := motion g u e
  have q : Square.Close (17*ε/192) (part (u.P z.row) z.bit true*T) (T*part (u.Q z.right) z.j true) := by
    apply Branch.mirror true u.pos
    intro i j bad
    exact u.test _ _ t i j (Bool.eq_false_iff.mpr (fun v => bad (h _ _ v)))
  have r : Square.Close (2*ε/32) (part (u.P x) z.snd true * (part (u.P x) z.fst true*T))
      (part (u.P x) z.fst true*T*part (u.Q z.right) z.j true) := by
    apply limited ne u.pos
    intro i j a' b'
    apply u.test _ _ b i j
    simp [play,e,b,a',w,b']
  have p := u.pos
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  have f := Phase3Small.Fern.comm_bound (slim (u.P x) z.fst) (slim (u.P z.row) z.bit)
    (part_proj (u.P x) z.snd true) (part_proj (u.Q z.right) z.j true)
    (T:=T) (a:=58*ε/96) (b:=17*ε/192) (c:=2*ε/32) (W:=W)
    (by simpa only [slim_proj] using v) (by simpa only [slim_proj] using q)
    (by simpa only [slim_proj] using r)
  simp only [slim_proj] at f
  exact f.trans (by linarith only [sq_nonneg ε])

#print axioms motion
#print axioms turn
end
end MIPStar.Connes.Phase3Gap.Fork
