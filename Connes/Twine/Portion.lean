module

public import Connes.Cross.Sound

@[expose] public section
/-! The partial branch proof with a separate budget for each direction. -/
namespace MIPStar.Connes.Twine

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section
variable {d k : ℕ}
section
variable {X Y Z W : Rect d k} {a b c : ℝ} {p q : U d}

/-- Projecting a partial relation to the initial corner.
Here X,Y,Z,W stand for Q,QP,R,RP on that corner. -/
theorem fourth {u v w : ℝ} (f : Square.Close b (X+Y) (Z+W))
    (hx : Cross.Fixed X a (-p)) (hy : Cross.Fixed Y u (-q))
    (hz : Cross.Fixed Z v p) (hw : Cross.Fixed W w (-p))
    (g : AtVec Y c (q*p) (p*q)) :
    Cross.Fixed Z (a+u+v+w+2*b+c) (-q) := by
  have z := hz
  unfold Cross.Fixed at z
  have m := (Square.Close.refl Z).add z
  have s := f.add (f.L p)
  rw [add_L,add_L,add_add_add_comm X,add_add_add_comm Z] at s
  have u := hx.vanish.add (Square.Close.refl (Y+L p Y))
  have t := m.add hw.vanish
  rw [zero_add] at u
  rw [add_zero] at t
  have eq := (u.symm.trans s).trans t
  have k := hy.of_negative
  have l := k.L p
  rw [inner_neg] at l
  rw [AtVec,L_mul,L_mul] at g
  have w := k.add (g.trans l)
  rw [← neg_add,← add_L] at w
  have j := (((eq.symm.L q).trans w).trans eq.neg).neg
  rw [add_L,neg_neg,neg_add] at j
  rw [Cross.Fixed,L_neg]
  have nc := (rectHSNorm_nonneg _ _).trans g
  exact doubled j (by linarith)

end

theorem rate {δ : ℝ} (m n : ℕ) :
    price δ (2*m+n+3) = 2*price δ m + price δ n + 262144*δ := by
  unfold price
  push_cast
  ring

section
variable {w l n : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {p q r : Pin w} {i j m : J} {x : I} {F : Scene g}

open Scene

theorem branch (h : Tick F p i x l)
    (t : Tick F q j x n)
    (e : apart i j m) (v : F.Keeps q j) (w : F.Keeps r m)
    (c : g.Branch p q r) :
    Tick F r m x (2*l+n+3) := by
  have nd := g.nonneg
  unfold Tick at h t ⊢
  have hx := t m
  rw [turn _ _ e.2.1] at hx
  have hy := (h j).through (F.after x p (v.all (adj x i)))
  rw [turn _ _ e.1] at hy
  have hz := w.local_eigen x
  have hw := (h m).through (F.after x p (w.all (adj x i)))
  rw [turn _ _ e.2.2] at hw
  have c' := F.commute x (show apart j m i from ⟨e.2.1,e.2.2.symm,e.1.symm⟩)
  have hg := F.after x p (c'.right (g.mirrored q))
  rw [AtVec,L_mul _ (g.u q),L_mul _ (g.u q)] at hg
  have hb := F.restrict_branch x c
  rw [add_L,add_L] at hb
  have u := fourth hb hx hy hz hw hg
  rw [← turn _ _ (Ne.symm e.2.1)] at u
  rw [← still _ x] at hz
  rw [rate]
  exact (from_two e.2.1 u hz).mono (by linarith only [nd])

#print axioms branch

end
end
end MIPStar.Connes.Twine
