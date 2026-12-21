import Connes.MuxMeasure

/-! Declarations formerly in `Connes.MuxMeasure` that no main theorem uses. -/

/-! MUX §2. A single measurement can report a four-valued symbol
at any of several positions. Observables read from the same report commute. -/
namespace MIPStar.Connes.Mux
open Square Win Matrix Finset
noncomputable section

variable {d : ℕ} {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]

namespace Meter
variable (p : Meter α d)

theorem at_obs (f : α → I) (v : I → ℂ) (a : α) :
    p.P a * (p.obs f).eval v = v (f a) • p.P a := by
  change p.P a * (∑ i, v i • p.bunch f i) = _
  rw [Finset.mul_sum,sum_eq_single (f a)]
  · rw [mul_smul_comm,mul_bunch,if_pos rfl]
  · intro i _ hi
    rw [mul_smul_comm,mul_bunch,if_neg hi.symm,smul_zero]
  · simp

theorem commute (f g : α → I) (u v : Bits) :
    (p.obs f).spin u * (p.obs g).spin v = (p.obs g).spin v * (p.obs f).spin u := by
  apply Subtype.ext
  change (p.obs f).eval _ * (p.obs g).eval _ = (p.obs g).eval _ * (p.obs f).eval _
  apply p.ext
  intro a
  rw [Matrix.mul_assoc,Matrix.mul_assoc,obs_at,obs_at,Matrix.mul_smul,Matrix.mul_smul,
    obs_at,obs_at,smul_smul,smul_smul,mul_comm]

#print axioms commute
end Meter
end
end MIPStar.Connes.Mux
