module

public import Connes.NineReturn

@[expose] public section
/-! NINE §2. Each compatible projected pair comes from one corner.
The second-row sign fixes the relative phase of the two contributions. -/
namespace MIPStar.Connes.Nine
open Square Matrix ThomGame.Analysis
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)

theorem near_row (j : J) (a b : I) (h : sign a j = sign b 1) :
    Close (32*ε) (target g a * (start g * cell g j b))
      (target g a * (g.atC (move j) * cell g j b)) := by
  have w := ((Close.lproj (g.from_zero (move j)) ((g.p 1).proj a)).rproj ((g.q j).proj b))
  have t : (g.p 1).P a * ((g.p 1).row j).val = pm (sign a j) • (g.p 1).P a :=
    (g.p 1).at_left (fun i => pm (sign i j)) a
  have s : ((g.q j).row 1).val * (g.q j).P b = pm (sign b 1) • (g.q j).P b :=
    (g.q j).at_right (fun i => pm (sign i 1)) b
  rw [Magic.F,Obs.shift_move,middle,L,R,← Matrix.mul_assoc,t,Matrix.smul_mul,
    Matrix.smul_mul,h] at w
  simp only [Matrix.mul_assoc,s,Matrix.mul_smul] at w
  have p := w.pm (sign b 1)
  rw [smul_smul,smul_smul,pm_sq,one_smul,one_smul] at p
  exact p

end
end MIPStar.Connes.Nine
