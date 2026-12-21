import Connes.Dinur.Power

/-! Declarations formerly in `Connes.Dinur.Power` that no main theorem uses. -/

/-! Scalar part of the matching-power bound. The analytic input is
the normalized two-event estimate for each exposed subset size. -/
namespace MIPStar.Connes.Dinur.Power
noncomputable section
set_option maxHeartbeats 1000000

/-- a,b and c,d are the nonnegative loss and win amplitudes of two
unit arrays. The square of their inner product is at least 1-2t. -/
theorem events {a b c d ε t : ℝ}
    (ac : 0 ≤ a*c) (ab : a^2+b^2=1) (cd : c^2+d^2=1)
    (common : ε ≤ c^2) (overlap : 1-2*t ≤ (a*c+b*d)^2) :
    ε ≤ 3*(a^2+t) := by
  have ub : a*c+b*d ≤ 1 := by
    nlinarith only [ab,cd,sq_nonneg (a-c),sq_nonneg (b-d)]
  have aux : (c-a)^2 ≤ 1-(a*c+b*d)^2 := by
    have id : 1-(a*c+b*d)^2-(c-a)^2 = 2*(a*c)*(1-(a*c+b*d)) := by
      have e := congrArg (fun z : ℝ => z * d^2) ab
      have f := congrArg (fun z : ℝ => (1-a^2) * z) cd
      dsimp at e f
      linarith only [e,f]
    linarith only [id,mul_nonneg ac (sub_nonneg.mpr ub)]
  nlinarith only [common,aux,overlap,sq_nonneg (3*a-c)]

theorem ticket_budget :
    4 * 126^2 * 12221 ≤ (2:ℕ)^30 ∧
    2^284 = (2:ℕ)^276 * 256 ∧ 256 * 10 > (9*32*7:ℕ) ∧
    nextLen 824 14000000 (nextLen 2250000 (2^44)
      (nextLen (3*2^33) (7*2^284) (2*2^284))) < 2^356 := by decide +kernel

#print axioms events
#print axioms ticket_budget
end
end MIPStar.Connes.Dinur.Power
