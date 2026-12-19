import Connes.Phase3Wing.Filter
import Connes.Phase3Wing.Slender

/-! The frame and its three axes stay in the original layer. Allow
individual signs to have a higher mirror cost, without repricing
the frame, its corners, or the gates used to move them. -/
namespace MIPStar.Connes.Phase3Wing.Localized
open Square Matrix AltPort Trit Clip Cross Scene Balance
noncomputable section
variable {d k w n l t : ℕ} {δ a b : ℝ} {T : Rect d k}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {F : Scene g}
  {P R S U₀ V₀ : U d} {p : Pin w} {i j m : J} {x y : I}
set_option maxHeartbeats 1700000
set_option maxRecDepth 32768

def Signed (T : Rect d k) (δ : ℝ) (P : U d) := ∃ u, Step (51520*δ) T T P u

def At (F : Scene g) (P : U d) (x y : I) (a : ℝ) :=
  ∀ j, Cross.Fixed (L P (F.corner x)) a (F.axis y j)

def Goes (F : Scene g) (P : U d) (i : J) (x : I) (n : ℕ) :=
  At F P x (adj x i) (n*δ)

def Edge (F : Scene g) (P : U d) (i : J) :=
  AtVec T (413000*δ) (g.u (F.addr i,0) * P) (P * g.u (F.addr i,0))

def Bond (T : Rect d k) (P R S : U d) (a : ℝ) :=
  Square.Close a (L R (T+L P T)) (L S (T+L P T))

theorem At.mono (h : At F P x y a) (e : a ≤ b) : At F P x y b :=
  fun i => (h i).mono e

theorem after (F : Scene g) (x : I) (s : Signed T δ P) (e : AtVec T a U₀ V₀) :
    AtVec (L P (F.corner x)) (a+103040*δ) U₀ V₀ := by
  obtain ⟨u,h⟩ := s
  have t := F.on_corner x (e.right h)
  rw [AtVec,Square.L_mul,Square.L_mul] at t
  exact t.mono (by linarith only)

theorem from_two (s : Signed T δ P) (e : i ≠ j)
    (u : Cross.Fixed (L P (F.corner x)) a (F.axis y i))
    (v : Cross.Fixed (L P (F.corner x)) b (F.axis y j)) :
    At F P x y (a+b+111232*δ) := by
  have ap := (rectHSNorm_nonneg _ _).trans u
  have bp := (rectHSNorm_nonneg _ _).trans v
  have n := g.nonneg
  intro r
  by_cases er : i = r
  · subst r
    exact u.mono (by linarith)
  by_cases fr : j = r
  · subst r
    exact v.mono (by linarith)
  have w := Localized.after F x s (F.pair y (show apart i j r from ⟨e,fr,er⟩))
  exact ((u.mul v).replace w.symm).mono (by linarith only)

theorem Edge.all (h : Edge F P i) (x : I) :
    AtVec T (413000*δ) (F.axis x i * P) (P * F.axis x i) := by
  rw [axis,atPin,split,bit_u,← twist_mul,← mul_twist]
  exact AtVec.signed h _

theorem Edge.fixed (h : Edge F P i) (x : I) :
    Cross.Fixed (L P (F.corner x)) (422216*δ) (F.axis x i) :=
  ((F.eigen x i).through (F.on_corner x (h.all x))).mono (by linarith only)

theorem Bond.restrict (h : Bond T P R S a) (F : Scene g) (x : I) :
    Bond (F.corner x) P R S a := by
  have v := F.restrict x (show Square.Close a _ _ from h)
  simp only [Bond,Scene.part,L,Scene.corner,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc] at v ⊢
  exact v

theorem side (h : Goes F P i x n)
    (c : Bond T (F.axis x i) P R (310184*δ)) :
    Goes F R i x (n+328616) := by
  have z := (Square.Close.refl (F.corner x)).add
    (show Square.Close (9216*δ) _ _ from F.eigen x i)
  have k := (((z.L P).symm.trans (c.restrict F x)).trans (z.L R))
  rw [add_L,add_L] at k
  have t := doubled k (b := 164308*δ) (by linarith only)
  exact fun j => ((h j).move t.symm).mono (by push_cast; linarith only)

theorem gate (h : Micro.Paid F p i x l) (t : Goes F P j (adj x i) n)
    (e : i ≠ j) (u : F.Keeps p i) (v : Edge F P j) (m : Signed T δ P)
    (c : AtVec T (413000*δ) (g.u p * P) (P * g.u p))
    {z : ℕ} (r : (if i=2 then 2*l else l) + n + 1480000 = z) : Goes F P j x z := by
  subst z
  have a := F.route_norm p x (show Square.Close _ _ _ from t i)
  rw [Scene.route_L,Scene.route_L] at a
  have b := Cross.Fixed.move a ((Twine.pass h u).L P)
  have w := F.on_corner x c
  rw [AtVec,Square.L_mul,Square.L_mul] at w
  have s := (b.move w).cancel (Localized.after F x m (u.all (adj (adj x i) j)))
  rw [Scene.turn _ _ (Ne.symm e),Scene.still,← Scene.turn _ _ (Ne.symm e)] at s
  have y := v.fixed x
  rw [← Scene.still _ x] at y
  apply (Localized.from_two m e s y).mono
  unfold Twine.fee
  split <;> push_cast <;> linarith only [g.nonneg]

theorem part_at (h : Micro.Paid F p i x l) (t : Goes F R j x n)
    (e : apart i j m) (v : Edge F R j) (z : Edge F S m)
    (r : Signed T δ R) (s : Signed T δ S)
    (c : Bond T (g.u p) R S (620000*δ)) {o : ℕ} (a : 2*l+n+3150000 = o) :
    Goes F S m x o := by
  subst o
  have hx := t m
  rw [turn _ _ e.2.1] at hx
  have hy := (h j).through (F.after x p (v.all (adj x i)))
  rw [turn _ _ e.1] at hy
  have hz := z.fixed x
  have hw := (h m).through (F.after x p (z.all (adj x i)))
  rw [turn _ _ e.2.2] at hw
  have c' := F.commute x (show apart j m i from ⟨e.2.1,e.2.2.symm,e.1.symm⟩)
  obtain ⟨_,rh⟩ := r
  have hg := F.after x p (c'.right rh)
  rw [AtVec,Square.L_mul _ R,Square.L_mul _ R] at hg
  have hb := c.restrict F x
  rw [Bond,add_L,add_L] at hb
  have t := Twine.fourth hb hx hy hz hw hg
  rw [← turn _ _ (Ne.symm e.2.1)] at t
  rw [← still _ x] at hz
  exact (Localized.from_two s e.2.1 t hz).mono (by push_cast; linarith only [g.nonneg])

#print axioms side
#print axioms gate
#print axioms part_at
end
end MIPStar.Connes.Phase3Wing.Localized
