module

public import Connes.Weighted.Price
public import Connes.FiveSharp.WeightedNear

@[expose] public section
/-! A comparison with control of both commutators on the original weight.
These elementary rules account for the suffix cost in the absence of
right invariance. -/

namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown ConnesSeven FiveSharp

variable {d : ℕ} {D : CMatrix d} {x y z w : UnitaryMatrix d} {α β : ℝ}

theorem disp_one (D : CMatrix d) : disp 1 D = 0 := by
  rw [disp_eq]
  change hsNorm (1 * D - D * 1) = 0
  simp

theorem disp_neg_one (D : CMatrix d) : disp (-1) D = 0 := by
  rw [disp_eq]
  change hsNorm (-1 * D - D * -1) = 0
  simp

structure Measured (D : CMatrix d) (α : ℝ) (x y : UnitaryMatrix d) : Prop where
  near : WeightedNear D α x y
  dx : disp x D ≤ α
  dy : disp y D ≤ α

namespace Measured

theorem pos (h : Measured D α x y) : 0 ≤ α := h.near.pos

theorem mono (h : Measured D α x y) (m : α ≤ β) : Measured D β x y :=
  ⟨h.near.mono m, h.dx.trans m, h.dy.trans m⟩

theorem refl (h : disp x D ≤ α) : Measured D α x x :=
  ⟨(WeightedNear.refl _ _).mono ((disp_pos _ _).trans h), h, h⟩

theorem one (D : CMatrix d) : Measured D 0 1 1 := refl (disp_one D).le

theorem symm (h : Measured D α x y) : Measured D α y x :=
  ⟨h.near.symm, h.dy, h.dx⟩

theorem trans (h : Measured D α x y) (k : Measured D β y z) :
    Measured D (α+β) x z :=
  ⟨h.near.trans k.near, h.dx.trans (le_add_of_nonneg_right k.pos),
    k.dy.trans (le_add_of_nonneg_left h.pos)⟩

theorem mul (h : Measured D α x y) (k : Measured D β z w) :
    Measured D (α+3*β) (x*z) (y*w) := by
  refine ⟨(h.near.mul k.near).mono ?_, (disp_mul _ _ _).trans ?_, (disp_mul _ _ _).trans ?_⟩
  · linarith only [k.dx]
  · linarith only [h.dx, k.dx, k.pos]
  · linarith only [h.dy, k.dy, k.pos]

theorem inv (h : Measured D α x y) : Measured D (3*α) x⁻¹ y⁻¹ := by
  refine ⟨h.near.inv.mono ?_, ?_, ?_⟩
  · linarith only [h.dx]
  · rw [disp_inv]; linarith only [h.dx, h.pos]
  · rw [disp_inv]; linarith only [h.dy, h.pos]

theorem conj (h : Measured D α x y) (a : UnitaryMatrix d) :
    Measured D (α + 2*disp a D) (ad a x) (ad a y) := by
  refine ⟨?_, (disp_mul _ _ _).trans ?_, (disp_mul _ _ _).trans ?_⟩
  · unfold ad
    simpa only [disp_inv] using (h.near.left a).right a⁻¹
  · rw [disp_inv]; linarith only [disp_mul a x D, h.dx]
  · rw [disp_inv]; linarith only [disp_mul a y D, h.dy]

theorem act (h : Measured D α x y) (k : Measured D β z w) :
    Measured D (6*α+3*β) (ad x z) (ad y w) := by
  refine ⟨((h.near.mul k.near).mul h.near.inv).mono ?_, ?_, ?_⟩
  · rw [disp_inv]; linarith only [h.dx, k.dx]
  · unfold ad
    apply (disp_mul _ _ _).trans
    rw [disp_inv]; linarith only [disp_mul x z D, h.dx, h.pos, k.dx, k.pos]
  · unfold ad
    apply (disp_mul _ _ _).trans
    rw [disp_inv]; linarith only [disp_mul y w D, h.dy, h.pos, k.dy, k.pos]

theorem comm (h : Measured D α x y) (k : Measured D β z w) :
    Measured D (6*α+8*β) (ck x z) (ck y w) := by
  refine ⟨?_, (disp_ck _ _ _).trans ?_, (disp_ck _ _ _).trans ?_⟩
  · rw [formula, formula]
    apply (((h.near.mul k.near).mul h.near.inv).mul k.near.inv).mono
    rw [disp_inv, disp_inv]
    linarith only [h.dx, k.dx]
  · linarith only [h.dx, h.pos, k.dx, k.pos]
  · linarith only [h.dy, h.pos, k.dy, k.pos]

theorem pow (h : Measured D α x y) (n : ℕ) : Measured D (n*(3*α)) (x^n) (y^n) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul] using one D
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem finish (hD : IsSelfAdjoint D) (hα : 0 ≤ α)
    (h : WeightedNear D (5*α) x y) (hy : disp y D ≤ 2*α) :
    Measured D (12*α) x y := by
  refine ⟨h.mono (by linarith), ?_, by linarith⟩
  have hw := (weighted_conjugate x y hD).trans
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  unfold disp at hy ⊢
  exact (triangle _ (Crown.act y D) _).trans (by linarith only [hw,hy])

theorem of_mul_inv (hD : IsSelfAdjoint D)
    (h : WeightedNear D α (x*y⁻¹) 1) (hy : disp y D ≤ 2*α) :
    Measured D (12*α) x y := by
  apply finish hD h.pos _ hy
  have ht := h.right y
  rw [inv_mul_cancel_right, one_mul] at ht
  exact ht.mono (by linarith)

end Measured

#print axioms Measured.comm
#print axioms Measured.of_mul_inv

end MIPStar.Connes.Weighted
