import Connes.Phase3Gap.Fork

/-! Mismatches between distinct coordinates and a conditional comparison. -/
namespace MIPStar.Connes.Phase3Gap.Fork
open Square Matrix AltPort Finset Weft
open Mux (Meter coarse_sq)
open Tight (meter slim slim_proj)
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {P R : Obs d} {Q : Obs k} {ε : ℝ}
variable {n m : ℕ} {c : Play n m} {s : Bay.Code n m} {x w : Fin n} {y : Fin m} {f : J}
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

theorem mask {j : J} (r : Bool) (pos : 0 ≤ ε)
    (h : ∀ a b, sign b 0 = r → sign a j ≠ sign b 1 → 32*size (P.P a*T*Q.P b) ≤ ε) :
    Square.Close (2*ε/32) (part P j true*(T*part Q 0 r))
      (T*part Q 0 r*part Q 1 true) := by
  have card (j : J) (p : Bool) : (univ.filter (fun a => sign a j = p)).card = 2 :=
    (show ∀ j b, (univ.filter (fun a => sign a j = b)).card = 2 by decide) j p
  have cut (v : Bool) :
      (univ.filter (fun b => (sign b 0,sign b 1) = (r,v))).card = 1 :=
    (show ∀ r v, (univ.filter (fun b => (sign b 0,sign b 1) = (r,v))).card = 1 by decide) r v
  have block (v w : Bool) (e : v ≠ w) :
      size (part P j v*(T*part Q 0 r)*part Q 1 w)^2 ≤ 2*(ε/32)^2 := by
    rw [← slim_proj,← slim_proj,← slim_proj,← Matrix.mul_assoc,Matrix.mul_assoc _ _
      ((slim Q 1).P w),slim,slim,slim,Nine.both,coarse_sq]
    refine le_trans (sum_le_sum (g:=fun a => if sign a j = v then 1*(ε/32)^2 else 0) ?_) ?_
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
        · rw [sum_const,cut,nsmul_eq_mul,Nat.cast_one]
      · simp [z]
    · rw [← Finset.sum_filter,sum_const,card,nsmul_eq_mul,Nat.cast_ofNat]
      exact le_of_eq (by ring)
  have p := block true false (by decide)
  have q := block false true (by decide)
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [← slim_proj P j true,← slim_proj Q 1 true,split_norm]
  simp only [slim_proj,Bool.not_true]
  linarith only [p,q]

theorem pair (u : Weft.Trial (Bay.play c s) T ε) {p : Bool} (a : Bay.side c s x w y f p) :
    Square.Close (2*ε/32) (part (u.P x) f true*T*part (u.Q y) 0 p)
      (T*(part (u.Q y) 0 p*part (u.Q y) 1 true)) := by
  rw [← Matrix.mul_assoc T, Matrix.mul_assoc (part (u.P x) f true)]
  apply mask p u.pos
  intro a' b' h bad
  exact u.test _ _ a.1 _ _ (Bool.eq_false_iff.mpr fun v => bad (a.2.2.2 a' b' v h))

theorem across (u : Weft.Trial (Bay.play c s) T ε) {p : Bool} (a : Bay.side c s x w y f p) :
    Square.Close (17*ε/192) (part (u.P w) 2 p*T) (T*part (u.Q y) 0 p) := by
  apply Branch.mirror p u.pos
  intro i j r
  exact u.test _ _ a.2.1 i j (Bool.eq_false_iff.mpr (fun v => r (a.2.2.1 i j v)))

theorem both (Q : Obs k) (p : Bool) :
    IsStarProjection (part Q 0 p*part Q 1 true) := by
  have h := part_comm Q 0 1 p true
  have f := part_proj Q 0 p
  have g := part_proj Q 1 true
  constructor
  · change _ * _ = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (part Q 1 true),← h,Matrix.mul_assoc _ (part Q 1 true),
      g.1,← Matrix.mul_assoc,f.1]
  · change (_*_)ᴴ = _
    rw [conjTranspose_mul,g.isSelfAdjoint.isHermitian.eq,f.isSelfAdjoint.isHermitian.eq,h]

theorem move (u : Weft.Trial (Bay.play c s) T ε) {v : Fin m}
    (a : Bay.side c s x w y f true) (b : Bay.side c s x w v f false) :
    ∃ W : U k, Step (58*ε/96) T T (Clip.reflect (part_proj (u.P x) f true)) W := by
  have h := (across u a).add (across u b)
  have e := part_sum (u.P w) 2
  rw [Fintype.sum_bool] at e
  rw [← Matrix.add_mul,e,Matrix.one_mul] at h
  have z := combined (part_proj _ _ _) (both _ _) (both _ _) h.symm (pair u a) (pair u b)
  exact ⟨_,z.mono (by linarith)⟩

#print axioms mask
#print axioms move
end
end MIPStar.Connes.Phase3Gap.Fork
