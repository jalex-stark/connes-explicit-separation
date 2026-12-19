import Connes.Phase3Small.DockAlgebra

namespace MIPStar.Connes.Phase3Small.Dock
open Square Matrix Weft Phase3Weft AltPort
open Win (sign)
open Drift (mask)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ a : ℝ}

def Masked (V : I → I → Bool) (i : J) (β : Bits) : Prop :=
  ∀ x y, V x y = false → β y = true ∧ sign x i = !(sign y 1)

instance (V : I → I → Bool) (i : J) (β : Bits) : Decidable (Masked V i β) := by
  unfold Masked; infer_instance

theorem retain (Q : Obs k) (β g : Bits) (h : ∀ y, g y = true → β y = true) :
    Q.pick β * Q.pick g = Q.pick g := by
  unfold Obs.pick
  rw [Q.eval_mul]
  congr 1
  funext i
  cases e : g i
  · simp [bit]
  · simp [bit,h i e]

theorem discard (Q : Obs k) (β g : Bits) (h : ∀ y, g y = true → β y = false) :
    Q.pick β * Q.pick g = 0 := by
  unfold Obs.pick
  rw [Q.eval_mul]
  have e : (fun i => bit (β i) * bit (g i)) = (fun _ => 0) := by
    funext i
    cases z : g i
    · simp [bit]
    · simp [bit,h i z]
  rw [e]
  simp [Obs.eval]

theorem pay (P : Obs d) (Q : Obs k) (V : I → I → Bool) (i : J) (β : Bits)
    (e : Masked V i β)
    (f : Square.Close a (part P i true*(T*Q.pick β)) (T*Q.pick β*part Q 1 true))
    (b : Bool) : size (part P i b*T*Q.pick (mask V i b)) ≤ a := by
  let g := mask V i b
  have h (y : I) (hy : g y = true) : β y = true ∧ sign y 1 = !b := by
    obtain ⟨u,z,t⟩ := of_decide_eq_true hy
    obtain ⟨v,r⟩ := e u y t
    change sign u i = b at z
    rw [← z,r,Bool.not_not]
    exact ⟨v,rfl⟩
  have y := retain Q β g (fun i h' => (h i h').1)
  have u := f.rproj (Q.pick_proj g)
  rw [Matrix.mul_assoc (part P i true),Matrix.mul_assoc T, y,
      Matrix.mul_assoc (T*Q.pick β)] at u
  change size (part P i b*T*Q.pick g) ≤ a
  rw [Matrix.mul_assoc]
  cases b
  · have m : part Q 1 true * Q.pick g = Q.pick g :=
      retain Q _ _ (fun z h' => by simp [(h z h').2])
    rw [m,Matrix.mul_assoc T,y] at u
    rw [Phase3Weft.complement,Matrix.sub_mul,Matrix.one_mul]
    exact u.symm
  · have m : part Q 1 true * Q.pick g = 0 :=
      discard Q _ _ (fun z h' => by simp [(h z h').2])
    rw [m,Matrix.mul_zero,Square.Close,sub_zero] at u
    exact u

theorem universal (Q : Obs k) : Q.pick (fun _ => true) = 1 := by
  simp only [Obs.pick,Obs.eval,bit,if_true,one_smul]
  exact (Tide.meter Q).ok.total

theorem expense (P R : Obs d) (Q : Obs k) (V : I → I → Bool)
    (i j : J) (β : Bits) (k0 : i ≠ j) (e : Masked V i β)
    (f : Square.Close (84000*δ) (part P i true*(T*Q.pick β)) (T*Q.pick β*part Q 1 true))
    (w : size (comm P R i j T)^2 ≤ (473000*δ)^2) :
    (∑ x, ∑ y, if V x y then 0 else
      blend (part P i (sign x i)) (part R j (sign x j)) T (Q.P y)) ≤
      (580000*δ)^2 := by
  refine Feather.side (H:=84000*δ) V k0 ?_ ?_ ?_ w
  · intro y x z g h
    exact (e x y g).2.trans (e z y h).2.symm
  · intro b
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (pay P Q V i β e f b) 2
  · linarith only [sq_nonneg δ]

#print axioms expense
end
end MIPStar.Connes.Phase3Small.Dock
