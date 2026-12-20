import Connes.GapFormal.QuadSecond
import Connes.GapFormal.SlotPower
import Connes.GapFormal.MenuSelect

/-! sec:packed. Actual uniform free game. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tableau
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open Passage
open Incidence (Pairing Design Label)
open Panel (Face word)

variable {Q W V I O A B C : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V)

/-- Exact ordered prompt pairs, with the two merged data readouts at 11 (sec:packed). -/
def bad : AKey → BKey → A → B → Bool
  | .one, .one => Panel.test11 T S
  | .one, .two => Tile.disagree T.spin T.seed
  | .one, .three _ => Tile.disagree (fun a => Tile.fuse (word T S a)) T.seed
  | .two, .one => Tile.disagree S.seed S.spin
  | .two, .three _ => Tile.disagree (fun a => Tile.fuse (word T S a)) S.spin
  | .three i, .one => Tile.disagree S.seed (Tile.col G P (word S T) i)
  | .three i, .two => Tile.disagree T.spin (Tile.col G P (word S T) i)
  | .three i, .three _ => Tile.disagree (fun a => Tile.fuse (word T S a))
      (Tile.last G P (word S T) i)
  | .ask, .one => Panel.testD T
  | .ask, .mirror => Panel.testM T
  | .ask, .ref i => Panel.testJ T i
  | .two, .ref i => Panel.testX T i
  | .one, .ask => fun a b => Panel.testD S b a
  | .mirror, .ask => fun a b => Panel.testM S b a
  | .ref i, .ask => fun a b => Panel.testJ S i b a
  | .ref i, .two => fun a b => Panel.testX S i b a
  | _, _ => fun _ _ => false

/-- All aliases receive unit question weight (sec:packed). -/
def game : Game Alice Bob A B where
  w _ _ := 1
  w_nonneg _ _ := by norm_num
  V x y a b := !bad T S G P x.1 y.1 a b

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- The rejection predicate on the actual questions is the role comparison (sec:packed). -/
lemma reject_eq (x : Alice) (y : Bob) (a : A) (b : B) :
    Connes.Dinur.BridgeJoin.reject (game T S G P) x y a b = bad T S G P x.1 y.1 a b := by
  simp [BridgeJoin.reject,game]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- Compute total question weight from the two alphabet sizes (sec:packed). -/
lemma total : (game T S G P).total = 1024*256 := by
  simp only [Game.total,game,sum_const,card_univ,nsmul_eq_mul,sizeA,sizeB,mul_one]
  norm_num

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- The physical question law is independent and uniform (sec:packed). -/
lemma free : Power.Free (game T S G P) := by
  intro x y
  rw [Game.μ,total]
  simp only [game,Draw.uniform,sizeA,sizeB]
  norm_num

#print axioms reject_eq
#print axioms free
end MIPStar.GapFormal.ScalePrice.Tableau
