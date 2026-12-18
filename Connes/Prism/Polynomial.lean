module

public import Connes.Prism.Orthogonal
public import Connes.Pack.Game

@[expose] public section
/-! The spectral sum D of the activated projections satisfies 2(2D−D²) = 1
when their two signs anticommute. The same polynomial separates the positive
and negative readings on the rectangular state. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square Trit
noncomputable section
variable {d k : ℕ} {P R A B : M k} {δ a : ℝ} {T : Rect d k}

def weight (X : M k) := (X+X-X*X)+(X+X-X*X)

theorem weight_herm (h : IsHermitian A) : IsHermitian (weight A) := by
  simp only [IsHermitian,weight,conjTranspose_add,conjTranspose_sub,conjTranspose_mul,h.eq]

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

theorem strip (z : size (T*A) ≤ δ) (h : IsStarProjection P) (g : IsStarProjection R)
    (e : A = P+R) : size (T*weight A) ≤ 8*δ := by
  have u := Wire.at_zero z
  have v := (u.rproj h).add (u.rproj g)
  rw [Matrix.zero_mul,Matrix.zero_mul,add_zero,← Matrix.mul_add,← e] at v
  have t := Cross.factor (Cross.reverse (Cross.factor u) v)
  simp only [add_zero,sub_zero] at t
  rw [weight, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc]
  exact (Wire.of_zero t).trans (by linarith)

theorem strip_two (z : size (T*P) ≤ δ) (w : size (T*R) ≤ δ)
    (h : IsStarProjection P) (g : IsStarProjection R) :
    size (T*weight (P+R)) ≤ 16*δ := by
  apply (strip (δ := δ+δ) _ h g rfl).trans
  · linarith
  · rw [Matrix.mul_add]
    exact (rectHSNorm_add_le _ _ _).trans (add_le_add z w)

theorem stripped {S : Rect k d} (z : size (A*S) ≤ δ) (t : size (B*S) ≤ δ)
    (p : IsStarProjection A) (r : IsStarProjection B) :
    size (weight (A+B)*S) ≤ 16*δ := by
  rw [size,← rectHSNorm_conjTranspose,conjTranspose_mul,
    (weight_herm (p.isSelfAdjoint.add r.isSelfAdjoint).isHermitian).eq]
  rw [size,← rectHSNorm_conjTranspose,conjTranspose_mul,
    p.isSelfAdjoint.isHermitian.eq] at z
  rw [size,← rectHSNorm_conjTranspose,conjTranspose_mul,
    r.isSelfAdjoint.isHermitian.eq] at t
  exact strip_two z t p r

end
end MIPStar.Connes.Prism
