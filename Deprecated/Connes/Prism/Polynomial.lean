import Connes.Prism.Polynomial
import Deprecated.Connes.Prism.Orthogonal
import Deprecated.Connes.Pack.Game

/-! Declarations formerly in `Connes.Prism.Polynomial` that no main theorem uses. -/

/-! The spectral sum D of the activated projections satisfies 2(2D−D²) = 1
when their two signs anticommute. The same polynomial separates the positive
and negative readings on the rectangular state. -/
namespace MIPStar.Connes.Prism

open Matrix AltPort Square Trit
noncomputable section
variable {d k : ℕ} {P R A B : M k} {δ a : ℝ} {T : Rect d k}

theorem weight_adj (A : M k) : (weight A)ᴴ = weight Aᴴ := by
  simp only [weight,conjTranspose_add,conjTranspose_sub,conjTranspose_mul]

theorem weight_total (z : Square.Close a (T*weight (P+R)) T)
    (h : size (T*P*R) ≤ δ) (g : size (T*R*P) ≤ δ) :
    Square.Close (4*δ+a) (T*(weight P+weight R)) T := by
  have k := Cross.factor ((Wire.at_zero h).add (Wire.at_zero g))
  rw [zero_add,zero_add,show 2*(δ+δ) = 4*δ by ring] at k
  refine Square.Close.trans ?_ z
  rw [Square.Close,← Matrix.mul_sub,show weight P + weight R - weight (P+R) =
      (P*R+R*P)+(P*R+R*P) by
    simp only [weight,add_mul,mul_add]
    abel]
  simp only [Matrix.mul_add,← Matrix.mul_assoc]
  exact Wire.of_zero k

end
end MIPStar.Connes.Prism
