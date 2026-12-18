module

public import Connes.CrownWeak
public import Mathlib.Tactic.NoncommRing

@[expose] public section
/-!
# Right-weighted relation distances

A suffix z contributes twice its displacement on the weight D. Prefixes are
unitary and preserve the comparison. The weight may be an arbitrary matrix.
-/

namespace MIPStar.Connes.FiveSharp

open Crown Crown.Grid ThomGame.Analysis ConnesSeven

variable {d : ℕ} {D : CMatrix d} {x y z w : UnitaryMatrix d} {α β θ : ℝ}

def WeightedNear (D : CMatrix d) (e : ℝ) (x y : UnitaryMatrix d) : Prop :=
  hsNorm ((x.val - y.val) * D) ≤ e

namespace WeightedNear

theorem pos (h : WeightedNear D α x y) : 0 ≤ α := (hsNorm_nonneg _).trans h

theorem mono (h : WeightedNear D α x y) (e : α ≤ β) : WeightedNear D β x y := le_trans h e

theorem refl (D : CMatrix d) (x : UnitaryMatrix d) : WeightedNear D 0 x x := by
  rw [WeightedNear, sub_self, zero_mul, hsNorm_zero]

theorem symm (h : WeightedNear D α x y) : WeightedNear D α y x := by
  rw [WeightedNear, sub_mul, hsNorm_sub_comm, ← sub_mul]
  exact h

theorem trans (h : WeightedNear D α x y) (k : WeightedNear D β y z) :
    WeightedNear D (α + β) x z := by
  rw [WeightedNear, sub_mul] at h k ⊢
  exact (triangle _ _ _).trans (add_le_add h k)

theorem left (h : WeightedNear D α x y) (z : UnitaryMatrix d) :
    WeightedNear D α (z * x) (z * y) := by
  change hsNorm ((z.val * x.val - z.val * y.val) * D) ≤ _
  rw [← mul_sub, mul_assoc, hsNorm_unitary_mul]
  exact h

theorem right (h : WeightedNear D α x y) (z : UnitaryMatrix d) :
    WeightedNear D (α + 2 * disp z D) (x * z) (y * z) := by
  let M := z.val * D - D * z.val
  have he : (x.val * z.val - y.val * z.val) * D =
      ((x.val - y.val) * D) * z.val + (x.val * M - y.val * M) := by
    unfold M
    noncomm_ring
  change hsNorm ((x.val * z.val - y.val * z.val) * D) ≤ _
  rw [he]
  refine (hsNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hsNorm_mul_unitary]; exact h
  · apply (hs_minus _ _).trans
    rw [hsNorm_unitary_mul, hsNorm_unitary_mul, disp_eq, two_mul]

theorem mul (h : WeightedNear D α x y) (k : WeightedNear D β z w) :
    WeightedNear D (α + 2 * disp z D + β) (x * z) (y * w) :=
  (h.right z).trans (k.left y)

theorem inv (h : WeightedNear D α x y) : WeightedNear D (α + 2 * disp x D) x⁻¹ y⁻¹ := by
  have m := (h.symm.left y⁻¹).right x⁻¹
  simpa only [inv_mul_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one, disp_inv] using m

theorem ck_one (h : WeightedNear D α (ck x y) 1) :
    WeightedNear D (α + 2 * disp (y * x) D) (x * y) (y * x) := by
  have m := h.right (y * x)
  rw [ck, inv_mul_cancel_right, one_mul] at m
  exact m

theorem add_exponents (h : WeightedNear D α (x ^ 19) 1) (a b : F) :
    WeightedNear D α (x ^ a.val * x ^ b.val) (x ^ (a + b).val) := by
  rw [← pow_add]
  rcases lt_or_ge (a.val + b.val) 19 with g | g
  · rw [ZMod.val_add_of_lt g]
    exact (refl _ _).mono h.pos
  · rw [ZMod.val_add_val_of_le g, pow_add]
    simpa only [mul_one] using h.left (x ^ (a + b).val)

theorem add_one (h : WeightedNear D α (x ^ 19) 1) (a : F) :
    WeightedNear D α (x ^ a.val * x) (x ^ (a + 1).val) := by
  simpa only [show (1 : F).val = 1 by decide, pow_one] using h.add_exponents a 1

end WeightedNear

/-- Four weighted relations and two commutator bounds on the weight. -/
structure WeightedLocal (D : CMatrix d) (θ : ℝ) (x y : UnitaryMatrix d) : Prop where
  dx : disp x D ≤ θ
  dy : disp y D ≤ θ
  ox : WeightedNear D θ (x ^ 19) 1
  oy : WeightedNear D θ (y ^ 19) 1
  first : WeightedNear D θ (ck (ck x y) x) 1
  second : WeightedNear D θ (ck (ck x y) y) 1

end MIPStar.Connes.FiveSharp
