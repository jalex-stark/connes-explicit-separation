module

public import Connes.HingeExtract
public import Connes.HeatRace
public import LeanMipstar.Game.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib
public import LeanMipstar.QInfo.TraceNorm
public import LeanMipstar.QInfo.Helstrom
public import Connes.Amplify.Table
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Connes.GyzInterface
public import LeanMipstar.Game.Defs
public import Connes.Amplify.Labels
public import Connes.Amplify.Product
public import Connes.SquarePrecision
public import Connes.FiniteSpec
public import Connes.ClipTurn
public import Connes.WirePins
public import Connes.Sync.Raw
public import Connes.TritGame
public import Connes.Sync.Four
public import Connes.TritKraus
public import Connes.TritTest
public import Connes.SquareBoard
public import Connes.SquareWalk
public import Connes.CrownLetters
public import Connes.SquareBudget
public import Connes.SquareExtract
public import Connes.SquareGame
public import Connes.SquareScore
public import Connes.Dilate.Main
public import Connes.CrownFinish
public import Connes.Move.Pad
public import Connes.Spin
public import Connes.Move.Locate
public import Connes.Move.Regular
public import Connes.Twins.Blocks
public import Connes.Twins.Change
public import Connes.Twins.Normalize
public import Connes.CrownReady
public import Connes.Cover.Coverage
public import Connes.Lines.Main
public import Connes.SixGate
public import Connes.Weighted.Itinerary
public import Connes.Weighted.Propagate
public import Connes.Accel.SumPath
public import Connes.Accel.Base
public import Connes.Weighted.Advance
public import Connes.Accel.Sharp
public import Connes.Weighted.Weight
public import Connes.Weighted.Phase
public import Connes.Accel.Six
public import Connes.Twins.Amp
public import Connes.Twins.Signs
public import Connes.Stack.Column
public import Connes.Refine.Interface
public import Connes.Twins.Product
public import Connes.Stack.Edit
public import Connes.Stack.Final
public import Connes.Stack.Cutoff
public import Connes.Stack.Prune
public import Connes.Stack.Expansion
public import Connes.Refine.Recover
public import Connes.Accel.Balanced
public import Connes.FineCut.Schedule
public import Connes.FineCut.Coarea
public import Connes.SmoothCover.Family
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round
public import Connes.FineCut.Trial
public import Connes.Refine.Layer
public import Connes.Refine.Mass
public import Connes.Refine.Reconstruct
public import Connes.Relax.Prepare
public import Connes.Relax.Domain
public import Connes.Ease.Support
public import Connes.Relax.Shift
public import Connes.Ramp.Test
public import Connes.Ramp.Parameters
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
/-! HINGE §7. Closed game and repetition bounds at the new
rectangular tolerance. -/
namespace MIPStar.Connes.Hinge
open Crown ThomGame.Analysis

theorem exclude {m : ℕ} (h0 : 64 ≤ m) (h1 : m ≤ 122) (q : Heat.Denial m) :
    ¬ Witness (tiny (m+91)) := by
  rintro ⟨d,k,T,u,v,ht,h,g⟩
  letI := Weighted.rows_ne ht
  obtain ⟨_,_,B,l⟩ := extract m 15 h0 h1 (by omega) T u v (tiny_pos _).le le_rfl ht h g
  exact q l

end MIPStar.Connes.Hinge
