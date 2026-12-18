module

public import Connes.BlockWing.Control

@[expose] public section
/-! Replace a ternary activation by its registered sign inside a
compression. The comparison uses only mirrors of the two keys. -/
namespace MIPStar.Connes.BlockWing

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Prism
noncomputable section
variable {d k w n : ℕ} {T : Rect d k} {δ a : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {p q s : Pin w}
  {X Y : Obs d} {P B S : U d} {V W : U k}

def patch (T : Rect d k) (P S : U d) :=
  L S (T + L P T) + L P (L S (T + L P T))

def Vanishes (T : Rect d k) (δ : ℝ) (P S : U d) :=
  Square.Close δ (patch T P S) (-(patch T P S))

theorem patch_sign {A : M d} (h : IsStarProjection A) (S : U d) (T : Rect d k) :
    let Z := A*L S (A*T)
    patch T (sign h) S = (Z+Z)+(Z+Z) := by
  dsimp only [patch]
  rw [sign_L,sign_L]
  rw [show T+(A*T+A*T-T) = A*T+A*T by abel,add_L,Matrix.mul_add]
  abel

theorem patch_move (h : AtVec T (86*δ) P B)
    (m : Step (80*δ) T T S V) (u : Step (80*δ) T T P W) :
    Square.Close (824*δ) (patch T P S) (patch T B S) := by
  have i := h.right m
  have j := h.right (m.comp u)
  rw [AtVec,L_mul,L_mul] at i
  simp only [AtVec,L_mul] at j
  have x := (show Square.Close (86*δ) _ _ from h).L S
  have y := (Square.Close.refl (L S T)).add x
  have k := y.L B
  rw [add_L,add_L] at k
  have z := y.add ((i.add j).trans k)
  simp only [patch,add_L]
  exact z.mono (by linarith)

theorem collapse (g : Registers T Q δ)
    (h : Meet T X (Clip.read Q p) (Clip.read Q q) δ)
    (k : Square.Close (3*δ) (active Y*T) (T*Clip.read Q s))
    (c : Clash T (seen X 0) (seen X 1) (seen Y 0) (seen Y 1) δ)
    (u : Slide T (8*price δ n) (g.u q) (g.u s) true) :
    Vanishes T (129*price δ n) (g.u p) (g.u s) := by
  have b := factor (factor (control g h k c u))
  rw [zero_add,zero_add,← patch_sign (active_proj X)] at b
  have z := (patch_move (key_act g p h.key) (g.mirrored s) (g.mirrored p)).trans b
  have t := z.neg.symm
  rw [neg_zero] at t
  exact (z.trans t).mono (by linarith only [price_base g.nonneg n,g.nonneg])

#print axioms collapse
end
end MIPStar.Connes.BlockWing
