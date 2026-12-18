module

public import Connes.Twine.FramePerfect
public import Connes.Twine.FrameCycles
public import Connes.ClipSound
public import Connes.Pack.Perfect
public import Connes.Sync.Main
public import Connes.Quota.Combine
public import Connes.HalfStack.Dimension
public import Connes.HalfStack.Interface
public import Connes.Orbit.Support
public import Connes.OneMatch.Pool
public import Connes.OneMatch.Prices
public import Connes.Rim.Transfer
public import Connes.Spare.Recovered
public import Connes.Spare.Perturb
public import Connes.Direct.Regular
public import Connes.Orbit.Anticommuting
public import Connes.SixThermal

@[expose] public section
/-! WIRE §5. Explicit shared matching sign questions, from Twine/chosen.json.
The finite table and both strategies are checked in the trusted model. -/
namespace MIPStar.Connes.Twine.Pins

open Square Frame

/-- Binary question for each live matching in each gate. -/
def addresses : List (J → Fin 61) :=
  [![0, 1, 2], ![3, 4, 5], ![6, 7, 8], ![3, 9, 0], ![10, 11, 5],
   ![12, 4, 0], ![0, 4, 13], ![3, 14, 15], ![0, 4, 16], ![3, 17, 18],
   ![19, 4, 20], ![21, 22, 5], ![23, 4, 24], ![25, 4, 26], ![27, 0, 5],
   ![0, 28, 5], ![3, 29, 30], ![0, 31, 5], ![0, 4, 32], ![33, 4, 0],
   ![34, 35, 5], ![0, 36, 5], ![37, 38, 5], ![39, 40, 16], ![0, 41, 26],
   ![27, 0, 42], ![0, 43, 26], ![0, 35, 24], ![12, 44, 0], ![19, 41, 0],
   ![0, 31, 16], ![45, 35, 0], ![10, 46, 0], ![47, 36, 0], ![12, 0, 20],
   ![0, 48, 16], ![10, 49, 30], ![23, 14, 0], ![0, 40, 24], ![27, 0, 50],
   ![19, 51, 0], ![10, 0, 18], ![52, 22, 0], ![0, 53, 13], ![21, 0, 54],
   ![37, 55, 18], ![0, 40, 13], ![0, 38, 16], ![0, 28, 56], ![0, 57, 56],
   ![0, 58, 13], ![0, 31, 59], ![60, 0, 32]]

/-- An old gate and a matching for each new binary question. -/
def pins : List (Fin 53 × J) :=
  [(0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1),
   (2,2), (3,1), (4,0), (4,1), (5,0), (6,2), (7,1), (7,2),
   (8,2), (9,1), (9,2), (10,0), (10,2), (11,0), (11,1), (12,0),
   (12,2), (13,0), (13,2), (14,0), (15,1), (16,1), (16,2), (17,1),
   (18,2), (19,0), (20,0), (20,1), (21,1), (22,0), (22,1), (23,0),
   (23,1), (24,1), (25,2), (26,1), (28,1), (31,0), (32,1), (33,0),
   (35,1), (36,1), (39,2), (40,1), (42,0), (43,1), (44,2), (45,1),
   (48,2), (49,1), (50,1), (51,2), (52,0)]

def plan : Wire.Plan 53 61 where
  addr x := addresses.get ⟨x.val,x.isLt⟩
  rep i := pins.get ⟨i.val,i.isLt⟩

def game : CGame := Wire.game table plan

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem valid : Wire.valid table plan = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem usable : Wire.usable table = true := by decide

theorem commuting : game.coValue = 1 := by
  obtain ⟨G,_,⟨t⟩⟩ := Twine.solution
  exact Wire.perfect valid t.base.nontrivial t.base.involution t.base.central
    (magic t) (fits t)

#print axioms valid

end MIPStar.Connes.Twine.Pins
