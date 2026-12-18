module

public import Connes.DoublePlacement
public import Connes.DuoData

@[expose] public section
/-! DOUBLE §4. Finite data from double_emit.py. -/
namespace MIPStar.Connes.Double.First
open Square

def rows : List J :=
  [0,0,0,0,2,2,1,2,2,1,1,1]

def cols : List J :=
  [2,1,2,0,0,1,1,0,2,0,1,2]

def across : List (ℕ × ℕ) :=
  [(2,4),(0,1),(3,8),(3,7),(0,1),(2,11),(2,3),(0,5),(2,2),(2,3),
    (1,6),(2,2),(8,4),(7,10),(4,0),(7,7),(7,5),(4,0),(6,3),(6,1),
    (10,11),(7,3),(7,1),(4,8),(7,3),(7,10),(4,0),(6,3),(6,6),(10,8),
    (6,4),(6,1),(10,2),(6,9),(6,1),(10,2)]

def reverse : List (ℕ × ℕ) :=
  [(0,0),(0,1),(3,8),(2,4),(0,4),(0,1),(1,1),(3,9),(0,0),(0,4),
    (1,1),(1,0),(9,11),(6,1),(10,11),(6,3),(6,3),(9,6),(6,1),(10,4),
    (9,11),(6,3),(11,1),(6,11),(4,0),(7,10),(4,0),(8,4),(4,4),(7,10),
    (4,6),(8,4),(4,0),(8,4),(4,6),(5,0)]

def left : List (Option (Fin 41)) :=
  [some (30),some (10),some (8),some (17),none,some (27),some (34),some (19),
    some (25),some (38),some (37),some 0,some (11),some (15),some 0,some (18),
    some (22),some (33),some (29),some (23),some (3),none,some (1),some (4),
    some (36),some (21),some (13),some 0,some (7),some 0,some (16),some (39),
    none,some (32),some (28),some (5),some (12),some (20),some 0,some (24),
    some (40),some (6),some (31),some (35),some (14),some (9),some (2),some (26)]

def right : List (Option (Fin 41 ⊕ Fin 41)) :=
  [none,some (.inl 28),some (.inl 36),some (.inl 30),none,
    some (.inl 11),some (.inl 20),some (.inl 26),some (.inl 19),some (.inl 34),
    some (.inl 8),some (.inl 0),some (.inl 7),some (.inl 12),some (.inl 27),
    some (.inr 0),none,some (.inl 10),some (.inl 29),some (.inl 24),
    some (.inl 1),some (.inl 17),some (.inl 22),some (.inl 31),some (.inl 23),
    some (.inl 37),some (.inl 21),some (.inl 13),none,some (.inl 33),
    some (.inl 6),some (.inl 38),some (.inl 5),some (.inl 35),some (.inl 3),
    some (.inl 14),some (.inl 32),some (.inl 2),some (.inl 40),some (.inl 39),
    none,some (.inl 18),some (.inl 16),some (.inl 25),none,
    some (.inl 9),some (.inl 4),some (.inl 15)]

def main : List ℕ :=
  [11,22,46,20,23,35,41,28,2,45,1,12,36,26,44,13,30,3,15,7,37,25,
    16,19,39,8,47,5,34,18,0,42,33,17,6,43,24,10,9,31,40]

def target : List ℕ :=
  [11,20,37,34,46,32,30,12,10,45,17,5,13,27,35,47,42,21,41,8,6,26,
    22,24,19,43,7,14,1,18,3,23,36,29,9,33,2,25,31,39,38]

def copies : List ℕ :=
  [14,38,27,14,27,29,14,29,14,11,27,27,27,27,14,38,11,29,29,11,29,38,
    11,14,11,11,27,11,38,11,38,11,11,11,11,38,11,14,14,14,14]

def mirror : ℕ := 15

end MIPStar.Connes.Double.First
