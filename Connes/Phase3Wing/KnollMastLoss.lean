import Connes.Phase3Wing.KnollMastDelivery

namespace MIPStar.Connes.Phase3Wing.Knoll.Mast
open Phase3Small
open Square Matrix Weft Phase3Weft AltPort
open Win (sign)
open Tide (slim slim_proj)
open Harbor (Rates alice bob)
open Phase3Small.Mast (Aim Tests Format pin asObs part_code)
open AltPort
open Mux (Meter)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
   {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ α β : ℝ} (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
   (a : Aim l m t)
set_option maxHeartbeats 1600000
theorem expense (P R : Obs d) (Q : Obs k) (V : I → I → Bool)
    (i j : J) (β : Bits) (k0 : i ≠ j) (e : Dock.Masked V i β)
    (f : Square.Close (71600*δ) (part P i true*(T*Q.pick β)) (T*Q.pick β*part Q 1 true))
    (w : size (comm P R i j T)^2 ≤ (486000*δ)^2) :
    (∑ x, ∑ y, if V x y then 0 else
      blend (part P i (sign x i)) (part R j (sign x j)) T (Q.P y)) ≤
      (584000*δ)^2 := by
  refine Feather.side (H:=71600*δ) V k0 ?_ ?_ ?_ w
  · intro y x z g h
    exact (e x y g).2.trans (e z y h).2.symm
  · intro b
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (Dock.pay P Q V i β e f b) 2
  · linarith only [sq_nonneg δ]

theorem special (tests : Tests (w:=w) τ r s u c a) (format : Format u c a)
    (P : Fin l → Obs d)
    (hp : P a.main = alice D a.main)
    (hq : P a.spare = asObs (pin D a) a.aux)
    (y : Fin m) (e : y ∈ c.choices (u.moved a.row).old) :
    loss P (u.moved a.row).first (u.moved a.row).last T
      (bob D (Fin.castAdd t y)) (c.check (u.moved a.row).old y) ≤ (584000*δ)^2 := by
  obtain ⟨h,f,i,g,j,o⟩ := format
  obtain ⟨p,q,k,b⟩ := delivery D a tests
  have b' : size (comm (asObs (pin D a) a.aux) (alice D a.main) a.aux a.primary T)^2 ≤ (486000*δ)^2 := by
    rw [← size_neg]
    simpa only [Phase3Weft.comm,Phase3Weft.delta,neg_sub] using b
  have pos := D.nonneg
  rcases o y e with ⟨rfl,h₁⟩|⟨rfl,h₂⟩|⟨rfl,h₃⟩
  · simp only [loss,readBit,f,i,g,j,hp,hq]
    refine expense _ _ _ _ a.primary a.aux _ h h₁ ?_ b
    rw [Dock.universal,Matrix.mul_one]
    exact k.mono (by linarith)
  · rw [loss_comm]
    simp only [loss,readBit,f,i,g,j,hp,hq]
    refine expense _ _ _ _ a.aux a.primary _ h.symm h₂ ?_ b'
    rw [part_code,Matrix.mul_assoc T]
    exact Square.Close.mono p (by linarith)
  · rw [loss_comm]
    simp only [loss,readBit,f,i,g,j,hp,hq]
    refine expense _ _ _ _ a.aux a.primary _ h.symm h₃ ?_ b'
    rw [part_code,Matrix.mul_assoc T]
    exact q

#print axioms special
end
end MIPStar.Connes.Phase3Wing.Knoll.Mast
