module

public import Connes.Cross.Edges

@[expose] public section
/-! The four directed estimates imply the anticommutation used to
reconstruct the missing half of a triple. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ a : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}

namespace Scene

variable {F : Scene g} {p : Pin w} {i j : J}

theorem together (F : Scene g) {u v : U d}
    (t : ∀ x, AtVec (F.corner x) a u v) : AtVec T (4*a) u v := by
  have s x := show Square.Close a (L u (F.corner x)) (L v (F.corner x)) from t x
  have h := ((s 0).add (s 1)).add ((s 2).add (s 3))
  simp only [← add_L,F.total] at h
  exact h.mono (by linarith)

theorem orientation (F : Scene g) {X : Rect d k} (x : I) (j : J) (u : U d) :
    AtVec X a (F.axis x j * u) (-(u * F.axis x j)) ↔
    AtVec X a (g.u (F.addr j,0) * u) (-(u * g.u (F.addr j,0))) := by
  rw [axis,atPin,split,bit_u]
  cases Win.sign x j
  · exact Iff.rfl
  · simp only [twist,ite_true,neg_prod,prod_neg,neg_neg]
    constructor <;> intro t <;> simpa only [neg_neg] using t.neg

theorem collect (h : ∀ x, F.Direction p x (adj x i) a) (e : i ≠ j) :
    Slide T (4*(a+9216*δ)) (g.u (F.addr j,0)) (g.u p) true := by
  apply F.together
  intro x
  apply (F.orientation x j (g.u p)).mp
  rw [AtVec,L_mul,L_neg,L_mul]
  have k := h x j
  rw [turn _ _ e] at k
  exact k.of_negative.trans ((Square.Close.L (F.eigen x j) (g.u p)).neg.symm)

theorem start (h : F.Keeps p i)
    (t : Slide T (131072*δ) (g.u (F.addr j,0)) (g.u p) true)
    (e : i ≠ j) (x : I) : F.Direction p x (adj x i) (163840*δ) := by
  have u := h.local_eigen x
  rw [← F.still x] at u
  have v : Fixed (L (g.u p) (F.corner x)) (131072*δ+9216*δ) (F.axis (adj x i) j) := by
    have z := F.on_corner x ((F.orientation x j (g.u p)).mpr t)
    rw [AtVec,L_mul,L_neg,L_mul] at z
    have w := z.trans (Square.Close.L (F.eigen x j) (g.u p)).neg
    rw [turn _ _ e,Fixed,L_neg]
    simpa only [neg_neg] using w.neg
  exact (from_two e u v).mono (by have := g.nonneg; linarith)

end Scene
end
end MIPStar.Connes.Cross
