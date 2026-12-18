module

public import Connes.SquareFrame

@[expose] public section
/-! SQUARES §3.1. Expand the four coordinate projections in the row
signs and transport them with the exact four shifts. -/
namespace MIPStar.Connes.Square

open ThomGame.Analysis Win Matrix Finset
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

/-- Coordinate i in Gray order. -/
def Obs.E (p : Obs d) (i : I) := p.P (gray i)

theorem Obs.Eproj (p : Obs d) (i : I) : IsStarProjection (p.E i) := p.proj _

theorem Obs.Eorth (p : Obs d) {i j : I} (h : i ≠ j) : p.E i * p.E j = 0 :=
  p.ok.orth _ _ ((Function.LeftInverse.injective gray_gray).ne h)

theorem Obs.Etotal (p : Obs d) : ∑ i, p.E i = 1 := by
  unfold E
  exact (Equiv.sum_comp (⟨gray,gray,gray_gray,gray_gray⟩ : I ≃ I) p.P).trans p.ok.total

theorem four_signs (i a : I) :
    1 + ∑ m : J, pm (ch i m) * pm (sign a m) = (if gray i = a then (4:ℂ) else 0) := by
  let z := fun b : Bool => if b then (-1 : ℤ) else 1
  have h : ∀ i a : I, 1 + (z (ch i 0) * z (sign a 0) +
      z (ch i 1) * z (sign a 1) + z (ch i 2) * z (sign a 2)) =
      (if gray i = a then (4 : ℤ) else 0) := by unfold z; decide
  have t := congrArg (Int.cast : ℤ → ℂ) (h i a)
  have c (b : Bool) : (z b : ℂ) = pm b := by cases b <;> simp [z,pm]
  rw [Fin.sum_univ_three]
  simpa only [Int.cast_add, Int.cast_mul, c, apply_ite (Int.cast : ℤ → ℂ),
    Int.cast_one, Int.cast_zero, Int.cast_ofNat] using t

theorem Obs.expand (p : Obs d) (i : I) :
    (4:ℂ) • p.E i = 1 + ∑ m, pm (ch i m) • (p.row m).val := by
  apply p.ext
  intro a
  have h (m : J) : (p.row m).val * p.P a = pm (sign a m) • p.P a := p.at_right _ _
  rw [smul_mul_assoc,add_mul,one_mul,Finset.sum_mul]
  simp only [smul_mul_assoc,h,smul_smul,← Finset.sum_smul]
  conv_rhs => lhs; rw [← one_smul ℂ (p.P a)]
  rw [← add_smul,four_signs,E]
  split
  next h => rw [h,p.ok.idem]
  next h => rw [p.ok.orth _ _ h,smul_zero,zero_smul]

theorem Obs.expand_apply (p : Obs d) (i : I) (X : Rect d k) :
    (4:ℂ) • (p.E i * X) = X + ∑ m, pm (ch i m) • L (p.row m) X := by
  rw [← Matrix.smul_mul,p.expand,Matrix.add_mul,Matrix.one_mul,Matrix.sum_mul]
  simp only [Matrix.smul_mul,L]

theorem Close.pm {X Y : Rect d k} (h : Close ε X Y) (b : Bool) :
    Close ε (pm b • X) (pm b • Y) := by
  rw [Close, ← smul_sub, size, rectHSNorm_smul, pm_norm,one_mul]
  exact h

theorem close_four {X Y : Rect d k} (h : Close (4*ε) ((4:ℂ) • X) ((4:ℂ) • Y)) :
    Close ε X Y := by
  rw [Close, ← smul_sub, size, rectHSNorm_smul, Complex.norm_ofNat] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 4)).mp h

namespace Magic
variable (g : Magic T ε)

/-- Unnormalized vector in the indicated corner. -/
def atC (i : I) := (g.p 0).E i * T

theorem shift_term (i j : I) (m : J) :
    Close (40*ε) (pm (ch j m) • L (g.F i) (L (g.u 0 m) T))
      (pm (ch (plus i j) m) • L (g.u 0 m) (L (g.F i) T)) := by
  have h := g.slide i m
  rw [Slide,AtVec,L_mul,L_twist,L_mul] at h
  have t := h.pm (ch j m)
  rw [smul_smul,mul_comm (pm _) (pm _),← pm_xor,ch_plus] at t
  exact t

theorem shift_corner (i j : I) :
    Close (30*ε) (L (g.F i) (g.atC j)) ((g.p 0).E (plus i j) * L (g.F i) T) := by
  apply close_four
  rw [atC,L,← Matrix.mul_smul,Obs.expand_apply,Obs.expand_apply]
  rw [Matrix.mul_add,Matrix.mul_sum]
  simp only [Matrix.mul_smul]
  have h := (Close.refl (L (g.F i) T)).add (Close.sum (g.shift_term i j))
  exact h.mono (by rw [Fintype.card_fin]; norm_num; linarith)

theorem shift_step (i j : I) :
    Step (32*ε) (g.atC j) (g.atC (plus i j)) (g.F i) (g.B i) := by
  have a := Close.lproj (g.F_mate i) ((g.p 0).Eproj (plus i j))
  rw [R,← Matrix.mul_assoc _ T] at a
  exact ((g.shift_corner i j).trans a).mono (by linarith only [g.pos])

#print axioms shift_step

end Magic
end
end MIPStar.Connes.Square
