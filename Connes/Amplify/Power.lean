import Connes.Amplify.Product
import LeanMipstar.NPA.Correlations
import LeanMipstar.ParRep.Pow

/-! Extend the public tensor construction to products of commuting correlations. -/
namespace MIPStar.Connes.Amplify

open Spatial SchmidtSlice Tsirelson
open scoped InnerProductSpace ComplexOrder
noncomputable section

variable {X Y A B : Type} [Fintype A] [Fintype B] {n : ℕ}
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem insert_corr (S : CoStrategy X Y A B H)
    (T : CoStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) K)
    (h : T.corr = Game.prodCorr S.corr n) : (insert S T).corr = Game.prodCorr S.corr (n+1) := by
  funext x y a b
  simp only [CoStrategy.corr,insert,pure_apply,pure_inner]
  rw [real_expect S,real_expect T,h,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [Game.prodCorr,Game.prodCorr,Fin.prod_univ_succ]

theorem qc_power (S : CoStrategy X Y A B H) (n : ℕ) :
    Game.prodCorr S.corr n ∈ qc (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) := by
  induction n with
  | zero =>
    refine ⟨H,inferInstance,inferInstance,inferInstance,emptyStrategy S,?_⟩
    funext x y a b
    simp [CoStrategy.corr,Game.prodCorr,emptyStrategy,inner_self_eq_norm_sq_to_K,S.norm_ψ]
  | succ n ih =>
    obtain ⟨K,_,_,_,T,hT⟩ := ih
    exact ⟨Space H K,inferInstance,inferInstance,inferInstance,insert S T,insert_corr S T hT⟩

#print axioms qc_power
end
end MIPStar.Connes.Amplify
