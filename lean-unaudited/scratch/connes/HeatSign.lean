import scratch.connes.HeatScores
import scratch.connes.TwineBias
import scratch.connes.SignFit.Final

/-! HEAT §6. The sign-sensitive rigidity estimate. -/
namespace MIPStar.Connes.Heat
open Terminal (Profile Provides)
open AltPort Crown SignFit
open ShortWalk (power)
open SignWalk (Budget)
variable {precision : ℕ} {a : ℝ} {p : Profile} {r : ℕ}

theorem signed (f : Provides p r) (hp : Budget precision p a) (up : r ≤ 77)
    (hs : tiny r ≤ tiny (8+power precision)*p.energy) : Rigidity (tiny (r+50)) := by
  intro d _ B g
  obtain ⟨q,s⟩ := base_paired (r:=r) g up le_rfl
  obtain ⟨h,k⟩ := base_paired (r:=r) (Relax.Four.inputs g) up le_rfl
  exact SignWalk.four f hp g q s h.ready k.ready (push r) hs (tiny_anti (by omega))

theorem deny (f : Provides p r) (hp : Budget precision p a (7/5)) (up : r ≤ 77)
    (hs : tiny r ≤ tiny (8+power precision)*p.energy) {d : ℕ} [NeZero d]
    {B : Weighted.Six d} (g : B.Inputs (tiny (r+50)) (tiny 15)) : False := by
  obtain ⟨q,s⟩ := six_paired (r:=r) g.toUnsigned.toStrong up le_rfl
  obtain ⟨h,k⟩ := six_paired (r:=r)
    (Relax.Independent.pad_unsigned g.toUnsigned).toStrong up le_rfl
  exact SignWalk.impossible f hp g q s h.ready k.ready (push r) hs le_rfl

theorem rigid_sign : Rigidity (tiny 121) :=
  signed providesFour Four.good (by decide) (by norm_num [tiny,power,Four.tuned])

theorem six_sign {d : ℕ} [NeZero d] {B : Weighted.Six d}
    (g : B.Inputs (tiny 118) (tiny 15)) : False :=
  deny providesSix Six.good (by decide) (by norm_num [tiny,power,Six.tuned]) g

theorem result_sign : Overview 121 222 := overview rigid_sign no_ratio (by decide)
theorem words_sign : Wheel.Gap Wheel.once (tiny 121/173) := result_sign.words
theorem shifted : Nest.ShortShifts 487 := Nest.shifts result_sign.scores.base

#print axioms rigid_sign
#print axioms six_sign
#print axioms result_sign
#print axioms words_sign
#print axioms shifted
end MIPStar.Connes.Heat
