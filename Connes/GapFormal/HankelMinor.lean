import Connes.GapFormal.HankelWeight

/-! Dinur/paper/costdirections.tex. The determinant realizes one
factor of the product. Track both line degree and the greatest-weight term. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

/-- Scale coordinate i by t to the power i squared (sec:directions). -/
def dilate (x : Point F) (t : F) : Point F := fun i => x i*t^(i.val^2)

open Adjacent
namespace Block
variable {n : ℕ} (l : Fin n ↪o Fin 18) (h : Separated l) (x : Point F)

/-- Each shifted minor is affine along every curve direction (sec:directions). -/
lemma degree (s : F) : Degree 1 (fun t => (minor l h (x+t • direction s)).det) := by
  have e (t : F) :
      minor l h (x+t • direction s) = minor l h x +
        t • Matrix.vecMulVec (fun i : Fin n => s^i.val) (fun j => s^(shift l j)) := by
    ext i j
    simp only [minor,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      direction,index,pow_add,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply]
  simp only [e]
  exact rank_one ..

open Equiv
/-- Signed summand of the determinant expansion for one permutation (sec:directions). -/
def contribution (σ : Perm (Fin n)) :=
  ((Perm.sign σ : ℤ) : F)*∏ i, minor l h x (σ i) i

/-- Track a permutation term under the weighted dilation (sec:directions). -/
theorem price (σ : Perm (Fin n)) :
    Highest (score l h σ) (contribution l h x σ)
      (fun t => contribution l h (dilate x t) σ) := by
  exact Highest.scale _ (Highest.prod (I:=Fin n) (w:=fun i => (index l h (σ i) i).val^2)
    (a:=fun i => x (index l h (σ i) i)) (f:=fun i t => dilate x t (index l h (σ i) i))
    univ fun i => Highest.term _ _)

/-- At the diagonal weight only the identity permutation contributes (sec:directions). -/
theorem piece (σ : Perm (Fin n)) :
    Highest (∑ i, (l i).val^2) (if σ = 1 then ∏ i, x (l i) else 0)
      (fun t => contribution l h (dilate x t) σ) := by
  split
  next e =>
    subst σ
    simpa only [contribution,score,Perm.one_apply,minor,Matrix.of_apply,diagonal,map_one,
      Units.val_one,Int.cast_one,one_mul] using price l h x 1
  next e => exact (price l h x σ).raise (unique l h σ e)

/-- The highest weighted coefficient of the minor is the product of its selected coordinates
(sec:directions). -/
theorem highest :
    Highest (∑ i, (l i).val^2) (∏ i, x (l i))
      (fun t => (minor l h (dilate x t)).det) := by
  have m := Highest.sum (a:=fun σ => if σ = 1 then ∏ i, x (l i) else (0:F))
    (f:=fun σ t => contribution l h (dilate x t) σ) (piece l h x)
  simp only [sum_ite_eq',mem_univ,if_true] at m
  simp only [Matrix.det_apply']
  exact m

end Block
#print axioms Block.degree
#print axioms Block.price
#print axioms Block.highest
end MIPStar.GapFormal.ScalePrice.Codes
