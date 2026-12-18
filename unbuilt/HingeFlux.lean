import scratch.connes.HingeGames
import scratch.connes.FluxFit.Final

/-! HINGE §8. Substitute the trace and compression estimates for the
two matching steps, retaining the heat and rectangular improvements. -/
namespace MIPStar.Connes.Hinge.Flux
open Crown AltPort FluxFit

theorem rigid : Rigidity (tiny 118) :=
  Heat.signed providesFour Four.good (by decide) (by norm_num [tiny,ShortWalk.power,Four.tuned])

theorem denial : Heat.Denial 115 := by
  intro d hd B g
  exact Heat.deny providesSix Six.good (by decide) (by norm_num [tiny,ShortWalk.power,Six.tuned]) g

theorem no : ¬ Witness (tiny 206) := exclude (by decide) (by decide) denial
theorem summary : Overview 118 206 := overview rigid no (by decide)
theorem words : Wheel.Gap Wheel.once (tiny 118/173) := summary.words
theorem trit : CountedTrit Twine.Short.game 621 := summary.trit
theorem kite : Duo.Result Duo.Dawn.kite 76 76 600 := summary.scores.kite
theorem hem : Duo.Result Duo.Dawn.hem 78 78 600 := summary.scores.hem
theorem reed : Duo.Result Duo.Dawn.reed 82 73 588 := summary.scores.reed
theorem cove : Duo.Result Duo.Bud.cove 94 94 554 := summary.scores.boards.narrow.cove
theorem equal : Gap Weft.Equal.board.game 524 := summary.scores.weft.equal.2
theorem braid : Gap Braid.Frame.game 512 := summary.scores.boards.minQuestions.frame
theorem arch : Gap Arch.Frame.game 508 := summary.scores.boards.arch.frame
theorem fold : Gap Fold65.game 450 := summary.scores.boards.equality.fold
theorem relay : Gap RelayFold.game 455 := summary.scores.boards.equality.relay
theorem shifted : Nest.ShortShifts 455 := Nest.shifts summary.scores.base
theorem averaged : Nest.Averaged 455 := Nest.averaged summary.scores.base

theorem low (k : ℕ) :
    (Nest.short k 455).coValue = 1 ∧ (Nest.short k 455).qValue ≤ (1/2:ℝ)^k ∧
      Nest.ShortSize k 455 := summary.menu.powers k

#print axioms rigid
#print axioms denial
#print axioms no
#print axioms summary
#print axioms averaged
#print axioms low
end MIPStar.Connes.Hinge.Flux
