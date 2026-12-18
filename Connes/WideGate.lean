module

public import Connes.WideAlice
public import Connes.WideBob

@[expose] public section
/-! DUO §1. Compatible intersections for the second and third rows.
The two endpoints of a Bob cell have equal contributions. -/
namespace MIPStar.Connes.Wide
open Square Matrix ThomGame.Analysis
open Win (sign colsign)
open Nine (middle)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)

theorem fixes (x : J) (hx : x ≠ 0) (a : I) (j : J) (i : I) :
    Close (5*ε) (target g x a * L (g.F (move j)) (g.atC i))
      (pm (phase x j i ^^ sign a j) • (target g x a * g.atC i)) := by
  have w : (g.p x).P a * (g.u x j).val = pm (sign a j) • (g.p x).P a :=
    (g.p x).at_left (fun i => pm (sign i j)) a
  have t := (cell g x hx j i).lproj ((g.p x).proj a)
  rw [Matrix.mul_smul,L,L,← Matrix.mul_assoc _ (g.u x j).val,w,Matrix.smul_mul,
    smul_smul,← pm_xor] at t
  exact t

theorem fixes_any (x : J) (hx : x ≠ 0) (a : I) (i : I) :
    ∃ f : Bool, Close (5*ε) (target g x a * L (g.F i) (g.atC i))
      (pm f • (target g x a * g.atC i)) := by
  rcases (by decide : ∀ i, i=0 ∨ ∃ j : J, i=move j) i with rfl|⟨j,rfl⟩
  · refine ⟨false,?_⟩
    rw [g.F_zero,L_one,show pm false = 1 from rfl,one_smul]
    exact (Close.refl _).mono (by linarith only [g.pos])
  exact ⟨_,fixes g x hx a j _⟩

theorem connects (j : J) (b : I) :
    Close (32*ε) (L (g.F (move j)) (base g j b * Nine.cell g j b))
      (pm (sign b 1) • (g.atC (hi j b) * Nine.cell g j b)) := by
  have w := Close.rproj (g.shift_step (move j) (lo j b)) ((g.q j).proj b)
  have s : ((g.q j).row 1).val * (g.q j).P b = pm (sign b 1) • (g.q j).P b :=
    (g.q j).at_right (fun i => pm (sign i 1)) b
  rw [jump,L,R,middle,Matrix.mul_assoc,Matrix.mul_assoc,s,Matrix.mul_smul] at w
  exact w

theorem near_row (x : J) (hx : x ≠ 0) (j : J) (a b : I)
    (h : sign a j = colsign b j x) :
    Close (37*ε) (target g x a * (base g j b * Nine.cell g j b))
      (target g x a * (g.atC (hi j b) * Nine.cell g j b)) := by
  have p := (fixes g x hx a j (lo j b)).rproj ((g.q j).proj b)
  rw [sign_rule _ _ _ _ hx h,Matrix.smul_mul,L,Matrix.mul_assoc,
    Matrix.mul_assoc,Matrix.mul_assoc] at p
  have t := (connects g j b).lproj ((g.p x).proj a)
  rw [Matrix.mul_smul] at t
  have w := (p.symm.trans t).pm (sign b 1)
  rw [smul_smul,pm_sq,one_smul,smul_smul,pm_sq,one_smul] at w
  exact w.mono (by linarith)

theorem double (x : J) (hx : x ≠ 0) (j : J) (a b : I)
    (h : sign a j = colsign b j x) :
    Close (38*ε) ((2:ℂ) • (target g x a * base g j b * Nine.cell g j b))
      (target g x a * T * Nine.cell g j b) := by
  have p := ((pair_band g j b).rproj ((g.q j).proj b)).lproj ((g.p x).proj a)
  rw [Matrix.mul_assoc T,holds,Matrix.add_mul,Matrix.mul_add] at p
  have w := (Close.refl (target g x a * (base g j b * Nine.cell g j b))).add
    (near_row g x hx j a b h)
  rw [two_smul,Matrix.mul_assoc,Matrix.mul_assoc (target g x a) T]
  exact (w.trans p).mono (by linarith)

#print axioms double
end
end MIPStar.Connes.Wide
