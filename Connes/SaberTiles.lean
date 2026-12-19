import Connes.ShardRules

/-! SPOOL §3. Placement found by Spool/formula.py, translated by Spool/tiles.py. -/
namespace MIPStar.Connes.Shard.SaberCase
open Square

def rows : List J :=
  [0,0,0,0,2,2,1,1,1,2,2,1]

def cols : List J :=
  [2,2,0,2,0,1,1,2,0,1,0,1]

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

def left : List (Option (Fin 40)) :=
  [some 0,some 38,some 4,some 0,some 0,some 19,some 0,some 21,
    some 2,some 17,some 1,some 26,some 31,some 16,some 32,some 23,
    some 0,some 15,some 20,some 37,some 8,some 0,some 11,some 33,
    some 13,some 3,some 0,some 12,some 34,some 28,some 7,some 24,
    some 22,some 25,some 39,some 18,some 5,none,some 9,none,
    some 29,some 30,some 10,some 6,some 36,some 14,some 35,some 27]

def right : List (Option (Fin 39 ⊕ Fin 40)) :=
  [some (.inl 18),some (.inl 5),some (.inl 33),none,some (.inl 20),
    some (.inl 14),some (.inl 13),none,some (.inl 11),none,
    some (.inl 38),some (.inl 26),some (.inl 37),some (.inl 31),some (.inl 34),
    some (.inl 8),none,some (.inl 19),some (.inl 3),some (.inl 22),
    some (.inl 2),none,some (.inl 12),some (.inl 9),some (.inl 4),
    some (.inl 15),none,some (.inl 24),some (.inl 6),some (.inl 25),
    some (.inl 16),some (.inl 17),some (.inl 21),some (.inl 28),none,
    some (.inl 7),some (.inl 35),some (.inl 30),some (.inl 10),some (.inl 32),
    some (.inl 23),some (.inl 27),none,none,some (.inl 1),
    some (.inl 0),some (.inl 36),some (.inl 29)]

def first : List ℕ :=
  [4,10,8,25,2,36,43,30,20,38,42,22,27,24,45,17,13,9,35,5,18,7,
    32,15,31,33,11,47,29,40,41,12,14,23,28,46,44,19,1,34]

def last : List ℕ :=
  [45,44,20,18,24,1,28,35,15,23,38,8,22,6,5,25,30,31,0,17,4,32,
    19,40,27,29,11,41,33,47,37,13,39,2,14,36,46,12,10]

def copies : List ℕ :=
  [4,4,0,3,4,4,4,3,26,3,21,21,21,6,4,4,6,6,4,0,4,16,
    16,4,16,4,16,4,0,4,4,4,4,4,4,4,4,4,4]

def part : List (Option J) :=
  [some 2,none,none,some 0,none,none,some 1,none,none,none,none,none,
    none,none,none,none,some 2,none,none,none,none,some 1,none,none,
    none,none,some 0,none,none,none,none,none,none,none,none,none,
    none,none,none,none,none,none,none,none,none,none,none,none]

def link : List ℕ :=
  [4,0,0,1,0,0,25,0,0,0,0,0,0,0,0,0,40,0,0,0,0,0,0,0,
    0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

end MIPStar.Connes.Shard.SaberCase
