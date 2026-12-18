module

public import Connes.MuxMeasure
public import Connes.SquarePhase
public import Connes.SquareSide
public import Connes.SquareBoard
public import LeanMipstar.Game.Basic

@[expose] public section
/-! MUX §8. A simultaneous row test and one pair of questions that
reads the original game. The extra two bits are zero on inactive questions. -/
namespace MIPStar.Connes.Mux
open Square Win

variable {a b n m : ℕ}

def compareBit (r : J) (t : J ⊕ J) (u v : I) : Bool :=
  match t with
  | .inl j => decide (sign u j = colsign v j r)
  | .inr j => decide (r = j → u = v)

namespace Schema

end Schema
end MIPStar.Connes.Mux
