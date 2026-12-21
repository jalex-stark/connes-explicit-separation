import Deprecated.Connes.Phase3Small.DockDeliveryBase
import Deprecated.Connes.Phase3Small.DockCheck

/-! Declarations formerly in `Connes.Phase3Small.DockDelivery` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Dock
open Square Matrix Weft
open Win (sign)
open Tide (slim slim_proj)
open Harbor (Rates alice bob)
open Mux (Meter)
open Phase3Weft (comm)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
   {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ α β : ℝ} (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
   (a : Aim l m t)

set_option maxHeartbeats 2600000 in
theorem delivery (tests : Tests (w:=w) τ r s u c a) :
    Near D a true (bob D (Fin.castAdd t a.high)) 52000 ∧
    Near D a false (bob D (Fin.castAdd t a.low)) 84000 ∧
    Square.Close (19000*δ) (part (alice D a.main) 1 true*T)
      (T*part (bob D (Fin.castAdd t a.first)) 1 true) ∧
    size (comm (alice D a.main) (asObs (pin D a)) 1 0 T)^2 ≤ (473000*δ)^2 := by
  obtain ⟨s',a₁,a₂,b₁,b₂,g₁,g₂⟩ := tests
  have pos := D.nonneg
  have f := agree D _ _ _ _ _ s' true
  have e := agree D _ _ _ _ _ a₁ true
  have h := agree D _ _ _ _ _ a₂ false
  have p := agree D _ _ _ _ _ b₁ true
  have q := agree D _ _ _ _ _ b₂ true
  have z := joined _ e h
  have left : Near D a true (bob D (Fin.castAdd t a.high)) 52000 := by
    have t := combine _ _ (slim (alice D a.neg) 0) (slim (bob D (Fin.castAdd t a.high)) 1) true
      ((slim (bob D (Fin.castAdd t a.high)) 0).proj true)
      (by simp only [slim_proj]; exact part_comm _ _ _ _ _) e p
    simp only [slim_proj,Matrix.mul_assoc] at t
    exact t.mono (by norm_num; linarith)
  have right : Near D a false (bob D (Fin.castAdd t a.low)) 84000 := by
    have t := combine _ _ (slim (alice D a.pos) 0) (slim (bob D (Fin.castAdd t a.low)) 1) false
      ((slim (bob D (Fin.castAdd t a.low)) 0).proj false)
      (by simp only [slim_proj]; exact part_comm _ _ _ _ _) h q
    rw [← exchange] at t
    simp only [slim_proj,Matrix.mul_assoc] at t
    exact t.mono (by norm_num; linarith)
  have l := gate D _ _ _ _ g₁
  have m := gate D _ _ _ _ g₂
  simp only [slim_proj,Nat.cast_ofNat] at f z
  simp only [Nat.cast_ofNat] at l m
  refine ⟨left,right,f,?_⟩
  have k := price (slim (alice D a.main) 1) (pin D a)
    (slim (bob D (Fin.castAdd t a.first)) 1) (part_proj (alice D a.main) 0 true)
    (Fern.both _ _) (Fern.both _ _) pos (by simpa only [slim_proj] using f)
    (z.mono (by linarith)) left right (by simpa only [slim_proj] using l)
    (by simpa only [slim_proj] using m)
  simpa only [Phase3Weft.comm,Phase3Weft.delta,asObs_part,slim_proj] using k

end
end MIPStar.Connes.Phase3Small.Dock
