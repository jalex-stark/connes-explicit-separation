import Connes.GapFormal.Mirrors

/-! Dinur/paper/costdirect.tex, mirrored measurements. Use the
diagonal argument of LeanMipstar/Tracial/Diagonal on our Synchronous
interface. No projectivity assumption in the commuting model. -/
noncomputable section
namespace MIPStar.GapFormal
open ContinuousLinearMap Finset
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 600000
variable {Z D H : Type} [Fintype D]

namespace Synchronous
section
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : CoStrategy Z Z D D H)
  (h : ∀ z a b, T.corr z z a b ≠ 0 → a = b)
include h

/-- Synchrony makes opposite copies of the same outcome agree on the state (sec:direct). -/
lemma diagonal (z : Z) (a : D) : T.alice z a T.ψ = T.bob z a T.ψ := by
  have off (i j) (hne : i ≠ j) : T.alice z i (T.bob z j T.ψ) = 0 := by
    have ha := (nonneg_iff_isPositive _).mpr (T.alice_pos z i)
    have hb := (nonneg_iff_isPositive _).mpr (T.bob_pos z j)
    have he : T.corr z z i j = 0 := Classical.byContradiction fun ne => hne (h _ _ _ ne)
    obtain ⟨U,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (Commute.mul_nonneg ha hb (T.comm z z i j))
    change (⟪T.ψ, (T.alice z i*T.bob z j) T.ψ⟫_ℂ).re = 0 at he
    rw [e,mul_apply,star_eq_adjoint,adjoint_inner_right] at he
    have hu : ‖U T.ψ‖^2 = 0 := (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm.trans he
    change (T.alice z i*T.bob z j) T.ψ = 0
    rw [e,mul_apply,norm_eq_zero.mp (sq_eq_zero_iff.mp hu),map_zero]
  have norm : ∑ b, T.bob z b T.ψ = T.ψ := by
    rw [← ContinuousLinearMap.sum_apply,T.bob_sum,one_apply]
  calc
    _ = ∑ b, T.alice z a (T.bob z b T.ψ) := by rw [← map_sum,norm]
    _ = T.alice z a (T.bob z a T.ψ) :=
      Fintype.sum_eq_single a (fun i hi => off _ _ hi.symm)
    _ = ∑ b, T.alice z b (T.bob z a T.ψ) :=
      (Fintype.sum_eq_single a (fun i hi => off _ _ hi)).symm
    _ = _ := by rw [← ContinuousLinearMap.sum_apply,T.alice_sum,one_apply]

/-- A mirrored projective strategy has symmetric joint probabilities (sec:direct). -/
lemma symmetric_cell (x y : Z) (a b : D) : T.corr x y a b = T.corr y x b a := by
  have e (z : Z) (i : D) : (T.alice z i).adjoint = T.alice z i := by
    rw [← star_eq_adjoint]
    exact (T.alice_pos z i).isSelfAdjoint
  unfold CoStrategy.corr
  rw [← diagonal T h,← diagonal T h,← e x a,adjoint_inner_right,e,
    ← e y b,adjoint_inner_right,e]
  exact inner_re_symm (𝕜:=ℂ) (T.alice y b (T.alice x a T.ψ)) T.ψ

end

/-- The synchronous correlation is symmetric under exchanging players (sec:direct). -/
theorem symmetric (S : Synchronous Z D) (x y : Z) (a b : D) :
    S.corr x y a b = S.corr y x b a := by
  obtain ⟨H',_,_,_,T,he⟩ := S.qc_mem
  rw [← he]
  apply symmetric_cell
  rw [he]
  exact S.agree

end Synchronous
#print axioms Synchronous.diagonal
#print axioms Synchronous.symmetric
end MIPStar.GapFormal
