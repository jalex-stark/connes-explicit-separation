import Connes.Phase3Small.DockMask
import Deprecated.Connes.Phase3Small.DockAlgebra

/-! Declarations formerly in `Connes.Phase3Small.DockMask` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Dock
open Square Matrix Weft Phase3Weft AltPort
open Win (sign)
open Drift (mask)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ a : ℝ}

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
