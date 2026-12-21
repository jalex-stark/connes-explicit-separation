import Deprecated.Connes.Phase3Small.FeatherCheckBase

namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true group zero)
open Tide (plain pick part_tag part_sign change_order)
open Beam (Rates hit)
open Beam.Read (alice bob)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {Z : Fin t → Fin m × J} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : LayoutOK (w:=w) s u c) (ready : Ready (w:=w) r s u c Z L)
    (valid : u.Valid c)

include h

end
end MIPStar.Connes.Phase3Small.Feather

namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true group zero)
open Tide (plain pick part_tag part_sign change_order)
open Beam (Rates hit)
open Beam.Read (alice bob)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {Z : Fin t → Fin m × J} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : LayoutOK (w:=w) s u c) (ready : Ready (w:=w) r s u c Z L)
    (valid : u.Valid c)

open Phase3Weft
theorem side {H K U : ℝ} {i j : J} {P R : Obs d} {Q : Obs k}
    (V : I → I → Bool) (e : i ≠ j)
    (hs : ∀ b a a', V a b = false → V a' b = false → sign a i = sign a' i)
    (hit : ∀ p, size (part P i p*T*Q.pick (mask V i p))^2 ≤ (H)^2)
    (bill : 30*H^2+8*K^2 ≤ 6*(U)^2)
    (w : size (comm P R i j T)^2 ≤ (K)^2) :
    (∑ a, ∑ b, if V a b then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T (Q.P b)) ≤
      (U)^2 := by
  let X := comm P R i j T
  let A := fun p => part P i p*T*Q.pick (mask V i p)
  let Z := fun b => ∑ p, size (A p*Q.P b)^2
  have hz : (∑ b, Z b) ≤ 2*(H)^2 := by
    unfold Z
    rw [sum_comm]
    simp_rw [← Energy.cols]
    exact (sum_le_sum (s:=univ) fun p _ => hit p).trans (by simp)
  have col (b : I) :
      6*(∑ a, if V a b then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T (Q.P b))
        ≤ 15*Z b + 8*size (X * Q.P b)^2 := by
    refine cost_column (P:=P) (T:=T) e (Q.P b) (fun a => V a b) (hs b)
      (sum_nonneg fun p _ => sq_nonneg _) ?_ R
    intro a ha
    refine le_trans ?_ (single_le_sum (f:=fun p => size (A p*Q.P b)^2)
      (fun _ _ => sq_nonneg _) (mem_univ (sign a i)))
    unfold A
    dsimp only
    rw [Matrix.mul_assoc _ (Q.pick _),Obs.pick,Q.at_right,mask_true V i ha]
    simp [bit]
  have total := sum_le_sum (s:=univ) fun b _ => col b
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Energy.cols Q X] at total
  change size X^2 ≤ _ at w
  rw [sum_comm]
  linarith only [total,hz,w,bill]

include h

include ready valid

end
end MIPStar.Connes.Phase3Small.Feather

namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true group zero)
open Tide (plain pick part_tag part_sign change_order)
open Beam (Rates hit)
open Beam.Read (alice bob)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {Z : Fin t → Fin m × J} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : LayoutOK (w:=w) s u c) (ready : Ready (w:=w) r s u c Z L)
    (valid : u.Valid c)

open Phase3Weft
include h ready valid

end
end MIPStar.Connes.Phase3Small.Feather
