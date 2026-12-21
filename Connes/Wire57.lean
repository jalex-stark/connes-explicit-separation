import Connes.WireSound
import Connes.WireShadow
import Connes.WireGame
import Connes.Cove57Perfect
import Connes.Cove57Cycles
import Connes.Cove57Table
import Connes.SquareGame

/-! WIRE §5. Explicit shared matching sign questions, from cove57.json.
The finite table and both strategies are checked in the trusted model. -/
namespace MIPStar.Connes.Wire57

open Square Cove57

/-- Binary question for each live matching in each gate. -/
def addresses : List (J → Fin 86) :=
  [![0, 1, 2], ![3, 4, 5], ![6, 7, 8], ![9, 10, 5], ![3, 11, 12],
   ![3, 13, 14], ![15, 4, 16], ![17, 4, 18], ![19, 4, 20], ![3, 21, 22],
   ![3, 23, 24], ![3, 25, 26], ![27, 28, 5], ![3, 29, 30], ![31, 4, 32],
   ![3, 33, 34], ![35, 4, 36], ![37, 38, 5], ![3, 39, 40], ![41, 4, 42],
   ![43, 44, 5], ![45, 4, 46], ![47, 48, 49], ![50, 4, 51], ![19, 52, 0],
   ![19, 53, 0], ![19, 0, 54], ![43, 0, 34], ![0, 55, 16], ![56, 13, 0],
   ![57, 0, 46], ![0, 58, 12], ![0, 59, 60], ![61, 13, 62], ![63, 0, 24],
   ![64, 0, 26], ![65, 0, 24], ![66, 10, 36], ![35, 23, 0], ![0, 28, 67],
   ![17, 29, 68], ![63, 0, 69], ![31, 70, 0], ![27, 71, 30], ![0, 10, 18],
   ![17, 23, 0], ![17, 25, 0], ![27, 0, 26], ![0, 72, 18], ![73, 21, 0],
   ![74, 75, 76], ![77, 78, 0], ![79, 80, 81], ![79, 82, 0], ![0, 83, 18],
   ![64, 0, 84], ![41, 85, 0]]

/-- An old gate and a matching for each new binary question. -/
def pins : List (Fin 57 × J) :=
  [(0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1),
   (2,2), (3,0), (3,1), (4,1), (4,2), (5,1), (5,2), (6,0),
   (6,2), (7,0), (7,2), (8,0), (8,2), (9,1), (9,2), (10,1),
   (10,2), (11,1), (11,2), (12,0), (12,1), (13,1), (13,2), (14,0),
   (14,2), (15,1), (15,2), (16,0), (16,2), (17,0), (17,1), (18,1),
   (18,2), (19,0), (19,2), (20,0), (20,1), (21,0), (21,2), (22,0),
   (22,1), (22,2), (23,0), (23,2), (24,1), (25,1), (26,2), (28,1),
   (29,0), (30,0), (31,1), (32,1), (32,2), (33,0), (33,2), (34,0),
   (35,0), (36,0), (37,0), (39,2), (40,2), (41,2), (42,1), (43,1),
   (48,1), (49,0), (50,0), (50,1), (50,2), (51,0), (51,1), (52,0),
   (52,1), (52,2), (53,1), (54,1), (55,2), (56,1)]

def plan : Wire.Plan 57 86 where
  addr x := addresses.get ⟨x.val,x.isLt⟩
  rep i := pins.get ⟨i.val,i.isLt⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem valid : Wire.valid table plan = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem usable : Wire.usable table = true := by decide

#print axioms valid

end MIPStar.Connes.Wire57
