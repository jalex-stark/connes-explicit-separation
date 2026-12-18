import Connes.HingeExtract
import Connes.HeatRace
import LeanMipstar.Game.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib
import LeanMipstar.QInfo.TraceNorm
import LeanMipstar.QInfo.Helstrom
import Connes.Amplify.Table
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Connes.GyzInterface
import LeanMipstar.Game.Defs
import Connes.Amplify.Labels
import Connes.Amplify.Product
import Connes.SquarePrecision
import Connes.FiniteSpec
import Connes.ClipTurn
import Connes.WirePins
import Connes.Sync.Raw
import Connes.TritGame
import Connes.Sync.Four
import Connes.TritKraus
import Connes.TritTest
import Connes.SquareBoard
import Connes.SquareWalk
import Connes.CrownLetters
import Connes.SquareBudget
import Connes.SquareExtract
import Connes.SquareGame
import Connes.SquareScore
import Connes.Dilate.Main
import Connes.CrownFinish
import Connes.Move.Pad
import Connes.Spin
import Connes.Move.Locate
import Connes.Move.Regular
import Connes.Twins.Blocks
import Connes.Twins.Change
import Connes.Twins.Normalize
import Connes.CrownReady
import Connes.Cover.Coverage
import Connes.Lines.Main
import Connes.SixGate
import Connes.Weighted.Itinerary
import Connes.Weighted.Propagate
import Connes.Accel.SumPath
import Connes.Accel.Base
import Connes.Weighted.Advance
import Connes.Accel.Sharp
import Connes.Weighted.Weight
import Connes.Weighted.Phase
import Connes.Accel.Six
import Connes.Twins.Amp
import Connes.Twins.Signs
import Connes.Stack.Column
import Connes.Refine.Interface
import Connes.Twins.Product
import Connes.Stack.Edit
import Connes.Stack.Final
import Connes.Stack.Cutoff
import Connes.Stack.Prune
import Connes.Stack.Expansion
import Connes.Refine.Recover
import Connes.Accel.Balanced
import Connes.FineCut.Schedule
import Connes.FineCut.Coarea
import Connes.SmoothCover.Family
import Connes.Resolve.Inverse
import Connes.Refine.Variance
import Connes.Refine.Round
import Connes.FineCut.Trial
import Connes.Refine.Layer
import Connes.Refine.Mass
import Connes.Refine.Reconstruct
import Connes.Relax.Prepare
import Connes.Relax.Domain
import Connes.Ease.Support
import Connes.Relax.Shift
import Connes.Ramp.Test
import Connes.Ramp.Parameters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! HINGE §7. Closed game and repetition bounds at the new
rectangular tolerance. -/
namespace MIPStar.Connes.Hinge
open Crown AltPort

theorem exclude {m : ℕ} (h0 : 64 ≤ m) (h1 : m ≤ 122) (q : Heat.Denial m) :
    ¬ Witness (tiny (m+91)) := by
  rintro ⟨d,k,T,u,v,ht,h,g⟩
  letI := Weighted.rows_ne ht
  obtain ⟨_,_,B,l⟩ := extract m 15 h0 h1 (by omega) T u v (tiny_pos _).le le_rfl ht h g
  exact q l

end MIPStar.Connes.Hinge
