import Connes.SaberTiles
import Deprecated.Connes.ShardRules

/-! Declarations formerly in `Connes.SaberTiles` that no main theorem uses. -/

/-! SPOOL §3. Placement found by Spool/formula.py, translated by Spool/tiles.py. -/
namespace MIPStar.Connes.Shard.SaberCase
open Square

def xs : List ℕ :=
  [3,8,5]

def ys : List ℕ :=
  [4,5,7]

def across : List (ℕ × ℕ) :=
  [(0,4),(0,5),(1,0),(2,10),(2,11),(1,0),(0,4),(0,5),(3,3),(0,8),
    (0,9),(1,7),(4,2),(9,6),(5,0),(4,2),(5,5),(5,0),(6,4),(11,6),
    (7,1),(8,10),(7,5),(7,1),(6,4),(11,9),(7,3),(4,8),(5,5),(5,0),
    (4,2),(5,11),(5,7),(8,10),(7,5),(7,1)]

def rev : List (ℕ × ℕ) :=
  [(1,7),(1,7),(2,2),(2,3),(0,8),(0,9),(1,6),(1,7),(0,8),(0,9),
    (2,2),(1,6),(8,0),(6,3),(11,10),(6,3),(6,4),(11,9),(6,9),(7,3),
    (7,10),(6,9),(7,10),(6,9),(4,0),(10,7),(4,2),(9,0),(4,2),(5,5),
    (9,5),(5,0),(4,2),(5,5),(4,2),(5,5)]

end MIPStar.Connes.Shard.SaberCase
