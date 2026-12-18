module

public import Connes.Inset.Estimate
public import Connes.LowWalk.Inputs

@[expose] public section
/-! Choose the final orbit projection tolerance before setting
the length of the averaging walk. -/
namespace MIPStar.Connes.ShortWalk
open ThomGame.Analysis Crown Terminal
open WordPush (word blend)
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d h : ℕ} {X Y : CMatrix d} {G : Fin h → UnitaryMatrix d}
variable {p : Profile} {B : StarSubalgebra ℂ (CMatrix d)}

def power (k : ℕ) := (k+8)*2
def reach (k : ℕ) := 2^(power k)+1

theorem mix [NeZero d] [NeZero h] (k : ℕ) (U : Fin h → UnitaryMatrix d) (P : CMatrix d → Prop)
    (hP : ∀ Y Z, P Y → P Z → P (blend Y Z))
    (ha : ∀ w : List (Fin h), w.length ≤ reach k → P (act (word U w) X))
    (hx : matrixOpNorm X ≤ 1) :
    ∃ Y, matrixOpNorm Y ≤ 1 ∧ cost U Y ≤ (tiny (k+8))^2 ∧ P Y := by
  apply WordPush.mix_aux U P hP ha hx
  apply lt_of_le_of_lt (pow_le_pow_left₀ (hsNorm_nonneg _) ((hsNorm_le_matrixOpNorm _).trans hx) 2)
  rw [tiny_pow,one_pow,reach,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    add_mul,one_mul]
  have ht : 2^power k*tiny ((k+8)*2) = 1 := by
    simpa only [Nat.zero_add,power,show tiny 0=1 from pow_zero _] using tiny_shift 0 (power k)
  rw [ht]
  exact lt_add_of_pos_right _ (tiny_pos _)

theorem projection (k : ℕ) (b : Regular p G B) (hf : p.factor ≤ 256)
    (hz : matrixOpNorm X ≤ 1) (hc : Crown.cost G X ≤ (tiny (k+8))^2) :
    ∃ z ∈ B, hsNorm (X-z) ≤ p.distance + tiny k := by
  obtain ⟨z,hz',_,hl⟩ := b.distance X hz
  refine ⟨z,hz',hl.trans ?_⟩
  have h := Real.sqrt_le_iff.mpr ⟨(tiny_pos _).le,hc⟩
  have l := mul_le_mul hf h (Real.sqrt_nonneg _) (by norm_num)
  rw [show (256:ℝ) = 2^8 by norm_num,tiny_shift] at l
  linarith only [l]

end
end MIPStar.Connes.ShortWalk
