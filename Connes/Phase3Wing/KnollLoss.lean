import Connes.Phase3Wing.KnollDelivery

namespace MIPStar.Connes.Phase3Wing.Knoll
open Phase3Small
open Square Matrix Weft Phase3Weft
open Win (sign)
open Tide (slim slim_proj)
open Harbor (Rates alice bob)
open AltPort
open Dock (Tests Format Aim Masked pay pin asObs asObs_part seen universal)
open Mux (Meter)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
   {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ α β : ℝ} (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
   (a : Aim l m t)
theorem expense (P R : Obs d) (Q : Obs k) (V : I → I → Bool)
    (i j : J) (β : Bits) (k0 : i ≠ j) (e : Masked V i β)
    (f : Square.Close (39500*δ) (part P i true*(T*Q.pick β)) (T*Q.pick β*part Q 1 true))
    (w : size (comm P R i j T)^2 ≤ (301000*δ)^2) :
    (∑ x, ∑ y, if V x y then 0 else
      blend (part P i (sign x i)) (part R j (sign x j)) T (Q.P y)) ≤
      (359000*δ)^2 := by
  refine Feather.side (H:=39500*δ) V k0 ?_ ?_ ?_ w
  · intro y x z g h
    exact (e x y g).2.trans (e z y h).2.symm
  · intro b
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (pay P Q V i β e f b) 2
  · linarith only [sq_nonneg δ]

set_option maxHeartbeats 1600000
theorem special (tests : Tests (w:=w) τ r s u c a) (format : Format u c a)
    (y : Fin m) (e : y ∈ c.choices (u.moved a.row).old) :
    loss (seen D a) (u.moved a.row).first (u.moved a.row).last T
      (bob D (Fin.castAdd t y)) (c.check (u.moved a.row).old y) ≤ (359000*δ)^2 := by
  obtain ⟨h,f,g,o⟩ := format
  obtain ⟨p,q,k,b⟩ := delivery D a tests
  have b' : size (comm (asObs (pin D a)) (alice D a.main) 0 1 T)^2 ≤ (301000*δ)^2 := by
    rw [← size_neg]
    simpa only [Phase3Weft.comm,Phase3Weft.delta,neg_sub] using b
  have pos := D.nonneg
  rw [f,g]
  rcases o y e with ⟨rfl,h₁⟩|⟨rfl,h₂⟩|⟨rfl,h₃⟩
  · simp only [loss,readBit,seen,if_neg h,if_true]
    refine expense _ _ _ _ 1 0 _ (by decide) h₁ ?_ b
    rw [universal,Matrix.mul_one]
    exact k.mono (by linarith)
  · rw [loss_comm]
    simp only [loss,readBit,seen,if_neg h,if_true]
    refine expense _ _ _ _ 0 1 _ (by decide) h₂ ?_ b'
    rw [asObs_part,Matrix.mul_assoc T]
    exact Square.Close.mono p (by linarith)
  · rw [loss_comm]
    simp only [loss,readBit,seen,if_neg h,if_true]
    refine expense _ _ _ _ 0 1 _ (by decide) h₃ ?_ b'
    rw [asObs_part,Matrix.mul_assoc T]
    exact q

#print axioms special
end
end MIPStar.Connes.Phase3Wing.Knoll
