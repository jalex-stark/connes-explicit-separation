module

public import Connes.WordPush.Correct
public import Connes.GyzInterface

@[expose] public section
/-!
# Smooth the sign

Smooth both the transported test and the unitary used to rotate it.
The conjugation by the second smoothing is a contraction. Its lamp
displacements pay a multiple of β even for the longest words.
-/
namespace MIPStar.Connes.SignWalk

open Crown ThomGame.Analysis Matrix ConnesALT ConnesRound
open Terminal (Regular Profile)
open WordPush (Inputs word smooth push)
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {X Y : CMatrix d} {β δ r : ℝ}
variable {H : Fin 5 → UnitaryMatrix d} {G : Fin 9 → UnitaryMatrix d}
variable {p : Profile} {A B : StarSubalgebra ℂ (CMatrix d)}

theorem product (u : UnitaryMatrix d) (hx : matrixOpNorm X ≤ 1)
    (hy : matrixOpNorm Y ≤ 1) : disp u (X*Y) ≤ disp u X + disp u Y := by
  rw [disp_eq,disp_eq,disp_eq]
  exact (hsNorm_commutator_mul_le _ _ _).trans
    (add_le_add (mul_le_of_le_one_right (hsNorm_nonneg _) hy)
      (mul_le_of_le_one_left (hsNorm_nonneg _) hx))

theorem sandwich (u : UnitaryMatrix d) (hx : matrixOpNorm X ≤ 1)
    (hy : matrixOpNorm Y ≤ 1) :
    hsNorm (act u X - Y*X*star Y) ≤ 2 * hsNorm (u.val-Y) := by
  change hsNorm (u.val * X * star u.val - _) ≤ _
  refine (triangle _ (Y*X*star u.val) _).trans ?_
  rw [← sub_mul,← sub_mul,← mul_sub,← star_sub,two_mul]
  refine add_le_add ?_ ?_
  · exact ((hsNorm_mul_le_right _ _).trans (mul_le_of_le_one_right (hsNorm_nonneg _)
      (by rw [matrixOpNorm_star]; exact matrixOpNorm_unitary_le u))).trans
      ((hsNorm_mul_le_right _ _).trans (mul_le_of_le_one_right (hsNorm_nonneg _) hx))
  · rw [star_eq_conjTranspose]
    refine (hsNorm_mul_le_left _ _).trans ?_
    rw [hsNorm_conjTranspose]
    exact mul_le_of_le_one_left (hsNorm_nonneg _) (Block.hmul hy hx)

theorem rotate (hp : Direct.Admissible p) (t : Inputs H G β)
    (a : Regular p H A) (b : Regular p G B) (u : UnitaryMatrix d) (hu : u.val ∈ B)
    (hy : matrixOpNorm Y ≤ 1) (hh : ∀ i, disp (H i) Y ≤ r) :
    ∃ Z ∈ A, matrixOpNorm Z ≤ 1 ∧ hsNorm (act u Y - Z) ≤
      p.price*(r+12*β) + (512*p.energy + 2*β) + p.distance := by
  have hn := matrixOpNorm_unitary_le u
  obtain ⟨V,hv,hd,he⟩ := smooth t.full hn (show (0:ℝ) ≤ 6 by norm_num) (by norm_num)
  have hv' : matrixOpNorm (star V) ≤ 1 := by rwa [matrixOpNorm_star]
  have h1 : matrixOpNorm (V*Y) ≤ 1 := Block.hmul hv hy
  have h2 : ∀ i, disp (H i) (V*Y*star V) ≤ r + 12*β := by
    intro i
    obtain ⟨j,hj⟩ := t.sub i
    have ej : disp (H i) V ≤ 6*β := hj ▸ he j
    have et : disp (H i) (star V) = disp (H i) V := by
      rw [disp_eq,disp_eq,hsNorm_unitary_commutator_star]
    linarith only [product (H i) h1 hv',product (H i) hv hy,ej,et,hh i]
  obtain ⟨Z,hz,nz,ez⟩ := Direct.to_alg hp a (Block.hmul h1 hv') h2
  exact ⟨Z,hz,nz,(triangle _ (V*Y*star V) _).trans
    (by linarith only [ez,sandwich u hy hv,hd,b.energy u.val hu hn])⟩

theorem signed (hp : Direct.Admissible p) (t : Inputs H G β)
    (a : Regular p H A) (b : Regular p G B) (w : List (Fin 9))
    {v : UnitaryMatrix d} (hv : Near δ (word G w) v)
    (hr : 2*δ + (256*p.energy + (1+10369*w.length)*β) +
      (p.price*(5*β+12*β) + (512*p.energy+2*β) + p.distance) ≤ r) :
    Direct.Signed A B v r := by
  intro u hu x hx
  have xn := matrixOpNorm_unitary_le x
  obtain ⟨Y,hy,hd,hh⟩ := push t.lamps t.press xn w
  obtain ⟨Z,hz,_,he⟩ := rotate hp t a b u hu hy hh
  change ∃ z ∈ A, q (act u (act v x.val) - z) ≤ _
  have h := triangle (act u (act v x.val)) (act u Y) Z
  rw [←map_sub,act_norm] at h
  have h' := triangle (act v x.val) (act (word G w) x.val) Y
  exact ⟨Z,hz,(hs_le_iff.mp (h.trans (by
    linarith only [h',hv.symm.action xn,hd,he,a.energy x.val hx xn,hr]))).1⟩

end
end MIPStar.Connes.SignWalk
