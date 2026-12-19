import Connes.Phase3Wing.Filter
import Connes.Twine.Rate

/-! Isolate the cost of a single shared report. Only the two comparisons
that refer to it and the commutator with its second control need to
pay the price of reconstructing a new mirror. -/
namespace MIPStar.Connes.Phase3Wing.Foil.Tint
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
variable {d k w : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {p q a b : Pin w} {X Y : Obs d} {B : M k}
set_option maxHeartbeats 1200000

def Joint (T : Rect d k) (δ : ℝ) (P V W : U d) :=
  Square.Close (310184*δ) (L V (T+L P T)) (L W (T+L P T))

structure Pivot (g : Registers T Q δ) (p q a b : Pin w) (S : U d) : Prop where
  first : Joint T δ (g.u p) (g.u q) S
  second : Joint T δ (g.u a) (g.u b) S
  commute : AtVec T (412592*δ) (g.u a * S) (S * g.u a)

theorem joint {P : M d} (sp : IsStarProjection P) (sb : IsStarProjection B)
    (m : Square.Close (40*(644*δ)) (P*T) (T*B))
    (h : Meet T X (Clip.read Q p) B δ)
    (u : Meet T X (Clip.read Q p) (Clip.read Q q) δ) :
    Joint T δ (g.u p) (g.u q) (Cross.sign sp) ∧
    AtVec T (412592*δ) (g.u p * Cross.sign sp) (Cross.sign sp * g.u p) := by
  have j := g.left_proj p
  have k := Clip.proj Q p
  have z := Foil.restrictive j sp k sb (g.agree p) m h
  have r := Foil.restrictive j (g.left_proj q) k (Clip.proj Q q) (g.agree p) (g.agree q) u
  refine ⟨(r.trans z.symm).mono (by linarith only),?_⟩
  exact (Foil.commute j sp k sb (g.agree p) m h).mono (by linarith only)

theorem pivot (c : Slide T (35936*δ) (g.u a) (g.u p) true)
    (sb : IsStarProjection B)
    (h : Meet T X (Clip.read Q p) B δ)
    (u : Meet T X (Clip.read Q p) (Clip.read Q q) δ)
    (j : Meet T Y (Clip.read Q a) B δ)
    (v : Meet T Y (Clip.read Q a) (Clip.read Q b) δ) :
    ∃ S, Pivot g p q a b S := by
  have n := g.nonneg
  have z := half_anti (g.left_proj a) (g.left_proj p) c
  have r := weight_transfer (g.left_proj a) (g.left_proj p) (Clip.proj Q a)
    (Clip.proj Q p) (g.agree a) (g.agree p)
  have e := weight_transfer (active_proj Y) (active_proj X) (Clip.proj Q a)
    (Clip.proj Q p) j.key h.key
  have m := (e.trans r.symm).trans z
  rw [← seen_sum Y 0,← seen_sum X 0] at m
  obtain ⟨P,sp,x⟩ := Balance.activate (port j (Clip.proj Q _) sb) (port h (Clip.proj Q _) sb) n sb m
  have y : Square.Close (40*(644*δ)) (P*T) (T*B) := x.mono (by linarith)
  obtain ⟨k,l⟩ := joint (g:=g) sp sb y j v
  exact ⟨Cross.sign sp,(joint (g:=g) sp sb y h u).1,k,l⟩

variable {l n : ℕ} {S : U d} {F : Scene g} {x : I} {i j m : J}
open Balance.Micro

theorem Joint.restrict {P V W : U d} (h : Joint T δ P V W) (F : Scene g) (x : I) :
    Square.Close (310184*δ)
      (L V (F.corner x + L P (F.corner x)))
      (L W (F.corner x + L P (F.corner x))) := by
  have z := F.restrict x (show Square.Close (310184*δ) _ _ from h)
  simp only [Scene.part,L,Scene.corner,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc] at z ⊢
  exact z

open Scene in
theorem skip (h : Paid F p i x l) (t : Paid F q j x n)
    (e : apart i j m) (v : F.Keeps q j) (z : F.Keeps b m)
    (c : Pivot g p q (F.atPin x m) b S) :
    Paid F b m x (2*l+n+1850000) := by
  have nd := g.nonneg
  unfold Paid at h t ⊢
  have hx := t m
  rw [turn _ _ e.2.1] at hx
  have hy := (h j).through (F.after x p (v.all (adj x i)))
  rw [turn _ _ e.1] at hy
  have co : AtVec T (412592*δ) (F.axis x m * S) (S * F.axis x m) := c.commute
  have hz := (F.eigen x m).through (F.on_corner x co)
  have fw := h m
  rw [turn _ _ e.2.2] at fw
  have cw : AtVec T (412592*δ) ((-F.axis x m) * S) (S * (-F.axis x m)) := by
    rw [neg_prod,prod_neg]
    exact co.neg
  have hw := fw.through (F.after x p cw)
  have cu := F.commute x (show apart j m i from ⟨e.2.1,e.2.2.symm,e.1.symm⟩)
  have hg := F.after x p (cu.right (g.mirrored q))
  rw [AtVec,L_mul _ (g.u q),L_mul _ (g.u q)] at hg
  have hb := c.first.restrict F x
  rw [add_L,add_L] at hb
  have u := Twine.fourth hb hx hy hz hw hg
  have a := (Square.Close.refl (F.corner x)).add
    (show Square.Close (9216*δ) _ _ from F.eigen x m)
  have d := (((a.L (g.u b)).symm.trans (c.second.restrict F x)).trans (a.L S))
  rw [add_L,add_L] at d
  have k := u.move (doubled d (b := 164308*δ) (by linarith only [nd]))
  rw [← turn _ _ (Ne.symm e.2.1)] at k
  have y := z.local_eigen x
  rw [← still _ x] at y
  push_cast
  exact (from_two e.2.1 k y).mono (by linarith only [nd])

#print axioms skip
end
end MIPStar.Connes.Phase3Wing.Foil.Tint
