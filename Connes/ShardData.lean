module

public import Connes.ShardRules

@[expose] public section
/-! SHARD §4. Finite data from shard_emit.py. -/
namespace MIPStar.Connes.Shard.Borrow
open Square

def rows : List J :=
  [1,1,1,1,2,2,2,0,2,0,0,0]

def cols : List J :=
  [0,2,0,2,1,0,2,1,1,2,1,0]

def xs : List ℕ :=
  [7,0,4]

def ys : List ℕ :=
  [2,7,3]

def across : List (ℕ × ℕ) :=
  [(2,5),(3,8),(3,9),(2,11),(1,7),(3,6),(2,2),(1,10),(2,3),(2,2),
    (1,7),(2,3),(4,0),(8,4),(6,6),(4,0),(5,7),(6,9),(5,11),(8,4),
    (6,1),(11,5),(7,7),(7,1),(4,0),(5,7),(6,3),(10,11),(7,8),(7,3),
    (10,2),(7,7),(7,1),(10,2),(7,10),(7,1)]

def rev : List (ℕ × ℕ) :=
  [(9,5),(7,1),(11,5),(7,1),(10,7),(7,5),(9,3),(7,7),(7,7),(11,1),
    (7,7),(9,5),(0,0),(0,1),(2,5),(3,9),(0,4),(0,0),(1,1),(3,8),
    (0,4),(0,1),(2,4),(1,0),(4,0),(6,6),(4,0),(6,6),(4,4),(5,0),
    (4,6),(8,4),(4,4),(6,6),(4,4),(5,0)]

def left : List (Option (Fin 40)) :=
  [some 34,none,some 11,some 23,some 20,some 39,some 29,some 18,
    none,some 3,some 1,some 31,some 35,some 12,some 14,some 30,
    some 13,some 21,some 5,some 17,some 15,some 0,some 16,some 0,
    some 2,some 27,some 10,some 8,some 0,some 25,some 32,some 7,
    some 0,some 19,some 33,some 0,some 24,some 38,some 9,some 0,
    some 4,some 28,some 36,some 6,some 22,some 37,some 0,some 26]

def right : List (Option (Fin 42 ⊕ Fin 40)) :=
  [some (.inl 12),some (.inl 5),some (.inl 18),some (.inl 13),some (.inl 15),
    none,some (.inl 30),some (.inl 31),some (.inl 38),some (.inl 10),
    some (.inl 4),none,some (.inl 14),some (.inl 1),some (.inl 32),
    some (.inl 33),some (.inl 2),some (.inl 34),some (.inl 37),some (.inl 24),
    some (.inl 8),some (.inl 3),some (.inl 39),some (.inl 19),none,
    some (.inl 20),some (.inl 22),some (.inl 23),some (.inl 29),none,
    some (.inl 7),some (.inl 26),none,some (.inl 17),some (.inl 35),
    some (.inl 40),some (.inl 36),some (.inl 21),some (.inl 11),some (.inl 27),
    some (.inl 16),some (.inl 28),none,some (.inl 25),some (.inl 6),
    some (.inl 9),some (.inl 41),some (.inl 0)]

def first : List ℕ :=
  [35,10,24,9,40,18,43,31,27,38,26,2,13,16,14,20,22,19,7,33,4,17,
    44,3,36,29,47,25,41,6,15,11,30,34,0,12,42,45,37,5]

def last : List ℕ :=
  [47,13,16,21,10,1,44,30,20,45,9,38,0,3,12,4,40,33,2,23,25,37,
    26,27,19,43,31,39,41,28,6,7,14,15,17,34,36,18,8,22,35,46]

def copies : List ℕ :=
  [21,35,32,23,23,35,21,35,21,23,23,35,21,39,39,28,28,28,35,39,39,35,
    46,46,32,32,32,46,35,32,46,35,35,35,35,35,35,35,35,35,35,35]

def part : List (Option J) :=
  [none,none,none,none,none,none,none,none,none,none,none,none,
    none,none,none,none,none,none,none,none,none,some 0,none,some 0,
    none,none,none,none,some 1,none,none,none,some 2,none,none,none,
    none,none,none,some 1,none,none,none,none,none,none,some 2,none]

def link : List ℕ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,0,1,
    0,0,0,0,13,0,0,0,37,0,0,0,0,0,0,13,0,0,0,0,0,0,41,0]

end MIPStar.Connes.Shard.Borrow
