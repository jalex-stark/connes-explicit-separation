module

public import Connes.WideStripe

@[expose] public section
/-! DUO §1. Every Bob cell admits a preparation from the same corner.
The preparation depends only on the Bob question and answer. -/
namespace MIPStar.Connes.Wide
open Square Matrix ThomGame.Analysis
open Win (sign)
open Nine (cell start times factor modulus factor_norm middle round_right)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)
abbrev cut (j : J) (b : I) := g.W (lo j b) (hi j b)
abbrev base (j : J) (b : I) := g.atC (lo j b)

theorem escapes (j : J) (b : I) :
    Close (33*ε) (base g j b * ((g.q j).row 1).val * cut g j b) 0 := by
  have h := (Close.symm (g.shift_step (move j) (hi j b))).rproj (g.Wproj (lo j b) (hi j b))
  rw [R,middle,L,backjump,Matrix.mul_assoc (g.F _).val] at h
  have z := (g.W_drop (ne j b)).symm.left (g.F (move j))
  rw [Matrix.mul_zero] at z
  exact (h.trans z).mono (by linarith)

theorem main_term (j : J) (b : I) :
    Close (2*ε) ((2:ℂ) • (base g j b * cell g j b))
      (base g j b + pm (sign b 1) • (base g j b * ((g.q j).row 1).val)) := by
  rw [← Matrix.mul_smul,cell,band_sum,Matrix.mul_add,Matrix.mul_smul,
    ← Matrix.mul_assoc]
  have p := (on_band g j b).symm
  exact (p.add ((p.right _).pm _)).mono (by linarith)

theorem back (j : J) (b : I) :
    Close (36*ε) ((2:ℂ) • (base g j b * cell g j b * cut g j b)) (base g j b) := by
  have t := (main_term g j b).rproj (g.Wproj (lo j b) (hi j b))
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul] at t
  have a := (escapes g j b).pm (sign b 1)
  rw [smul_zero] at a
  have w := (g.W_keep (lo j b) (hi j b)).symm.add a
  rw [add_zero] at w
  exact (t.trans w).mono (by linarith)

theorem back_cut (j : J) (b : I) :
    Close (38*ε) ((2:ℂ) • (base g j b * cut g j b * cell g j b * cut g j b))
      (base g j b) := by
  have a := ((g.W_keep (lo j b) (hi j b)).symm.rproj
    ((g.q j).proj b)).rproj (g.Wproj (lo j b) (hi j b))
  have t := times a 2
  rw [Complex.norm_ofNat] at t
  exact (t.trans (back g j b)).mono (by linarith)

theorem prepare (j : J) (b : I) :
    ∃ v : U k, Close (40*ε) (base g j b * v.val)
      (factor • (base g j b * cell g j b)) := by
  let V := factor • (cut g j b * cell g j b)
  have m : Close (38*ε) (base g j b * V * Vᴴ) (base g j b) := by
    have a : (cell g j b)ᴴ = cell g j b := ((g.q j).proj b).isSelfAdjoint
    have e : (cut g j b)ᴴ = cut g j b :=
      (g.Wproj (lo j b) (hi j b)).isSelfAdjoint
    have w : cell g j b * cell g j b = cell g j b := ((g.q j).proj b).isIdempotentElem
    unfold V
    rw [conjTranspose_smul,conjTranspose_mul,a,e]
    have m' : star factor * factor = 2 := (mul_comm _ _).trans modulus
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    first | rw [modulus] | rw [m']
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (cell g j b) (cell g j b),w]
    simpa only [Matrix.mul_assoc] using back_cut g j b
  obtain ⟨v,p⟩ := round_right _ _ m
  have t := times ((g.W_keep (lo j b) (hi j b)).symm.rproj ((g.q j).proj b)) factor
  refine ⟨v,?_⟩
  unfold V at p
  rw [Matrix.mul_smul,← Matrix.mul_assoc] at p
  exact (p.trans t).mono (by nlinarith only [factor_norm,g.pos])

theorem to_bob (j : J) (b : I) :
    ∃ v : U k, Close (72*ε) (start g * v.val)
      (factor • L (g.F (lo j b)) (base g j b * cell g j b)) := by
  obtain ⟨v,h⟩ := prepare g j b
  have p := (Close.symm (g.to_zero (lo j b))).right v
  have q := h.left (g.F (lo j b))
  rw [L,R,Matrix.mul_assoc (g.F _).val] at p
  rw [Matrix.mul_smul] at q
  refine ⟨g.B (lo j b)*v,?_⟩
  change Close _ (R (g.B (lo j b)*v) (start g)) _
  rw [R_mul]
  exact (p.trans q).mono (by linarith)

#print axioms to_bob
end
end MIPStar.Connes.Wide
