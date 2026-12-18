module

public import Connes.BlockBias.Crop

@[expose] public section
/-! Kill the common involution by tensoring with an unsigned copy. -/
namespace MIPStar.Connes.BlockBias

open Square ThomGame.Analysis Matrix
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a : ℝ} {x y p q : U d} {r s : U k}

def link (x y : U d) : U (d*d) := both (x,y)

theorem link_mul (x y p q : U d) : link x y * link p q = link (x*p) (y*q) :=
  (map_mul both (x,y) (p,q)).symm

theorem link_inv (x y : U d) : (link x y)⁻¹ = link x⁻¹ y⁻¹ :=
  (map_inv both (x,y)).symm

theorem link_one : link (1 : U d) 1 = 1 := map_one both

theorem link_sign : link (-1 : U d) 1 = -1 := both_sign

theorem link_cancel : link (-1 : U d) (-1) = 1 :=
  Subtype.ext ((box_neg (1 : M d) 1).trans box_one)

def echo (T : Rect d k) := (1/2 : ℂ) • box T T

theorem echo_size (h : size T = 1) : size (echo T) = 1/2 := by
  rw [echo,size,rectHSNorm_smul,← size,box_size,h]
  norm_num

theorem echo_step (h : size T = 1) (e : Step a T T x r) (f : Step a T T y s) :
    Step a (echo T) (echo T) (link x y) (link r s) :=
  ((both_step h e f).scale (1/2:ℂ)).mono (by norm_num; linarith)

theorem echo_vec (h : size T = 1) (e : AtVec T a x p) (f : AtVec T a y q) :
    AtVec (echo T) a (link x y) (link p q) :=
  ((both_vec h e f).scale (1/2:ℂ)).mono (by norm_num; linarith)

theorem unsigned (h : size T = 1) (e : AtVec T a x 1) : AtVec (echo T) a (link x x) 1 := by
  have i := echo_vec h e e
  rwa [link_one] at i

theorem original (h : size T = 1) (e : AtVec T a x 1) : AtVec (echo T) a (link x 1) 1 := by
  have b := (rectHSNorm_nonneg _ _).trans e
  have i := echo_vec h e ((AtVec.refl T 1).mono b)
  rwa [link_one] at i

theorem marked (h : size T = 1) (e : AtVec T a x (-1)) :
    AtVec (echo T) a (link x 1) (-1) := by
  have b := (rectHSNorm_nonneg _ _).trans e
  have i := echo_vec h e ((AtVec.refl T 1).mono b)
  rwa [link_sign] at i

theorem unbias (h : size T = 1) (e : AtVec T a x 1 ∨ AtVec T a x (-1)) :
    AtVec (echo T) a (link x x) 1 := by
  rcases e with e|e
  · exact unsigned h e
  have i := echo_vec h e e
  rwa [link_cancel] at i

#print axioms unbias
#print axioms marked

end
end MIPStar.Connes.BlockBias
