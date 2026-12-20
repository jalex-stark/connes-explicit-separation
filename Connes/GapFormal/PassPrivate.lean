import Connes.GapFormal.PassLift

/-! costshift.tex. Old-question strategies chosen with private tapes. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Passage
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

/-- A uniform sample given just the old question, coupled to the actual seed by an additive
change of private tape. Only the coupling identity is needed for soundness (sec:freegame). -/
structure Fiber {Q V : Type} [AddCommGroup V] (p : Twist V)
    (ask : V → Q) (K : Scheme Q V) where
  sample : Q → V → V
  factor : ∀ s k u, p.bit u (sample (ask s) (s+k)) = (p.bit u s ^^ K.mark (ask s) u k)

variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (p : Twist V)
local notation "Z" => Q × V

variable (d : Fiber p T.ask T.scheme)

/-- For fixed shared branch r and private tape k this is an old-game measurement (sec:freegame). -/
def privateRead (r k : V) (q : Q) :=
  group (reflect X (fun u => p.bit u (d.sample q k + r)) J) T.old

/-- Observable implementing a move by a specified vector (sec:freegame). -/
def move (x : V) := obs X (fun u => p.bit u x)

omit [Fintype Q] [Fintype I] [Fintype A] [Fintype B] [DecidableEq Q] [DecidableEq V]
  [DecidableEq I] in
/-- Express the private move through the common translation and local walk (sec:freegame). -/
lemma forward (s k r : V) :
    move X p (d.sample (T.ask s) (s+k)+r) =
    move X p (s+r) * walk T.scheme X (T.ask s) k := by
  rw [move,move,Travel.walk,obs_mul]
  refine congrArg (obs X) (funext fun u => ?_)
  rw [p.right,d.factor,p.right]
  simp only [Bool.xor_assoc]
  rw [Bool.xor_comm (T.scheme.mark _ _ _)]

omit [Fintype Q] [Fintype I] [Fintype A] [Fintype B] [DecidableEq Q] [DecidableEq V]
  [DecidableEq I] in
/-- Factor the private move in the opposite order (sec:freegame). -/
lemma backward (s k r : V) :
    move X p (d.sample (T.ask s) (s+k)+r) =
    walk T.scheme X (T.ask s) k * move X p (s+r) := by
  rw [forward,move,Travel.walk,obs_mul,obs_mul]
  exact congrArg (obs X) (funext fun _ => Bool.xor_comm _ _)

variable {C : Type} [Fintype C] [DecidableEq C] (f : V → I → C)

omit [Fintype Q] [Fintype B] [DecidableEq Q] [DecidableEq V] in
/-- Read the privately shifted answer by conjugating the recovered summary (sec:freegame). -/
lemma shifted (s k r : V) (c : C) :
    (group (privateRead T J X p d r (s+k) (T.ask s)) (f s)).E c =
      (move X p (s+r))ᴴ * (shift T f J X k s).E c * move X p (s+r) := by
  rw [privateRead,Travel.regroup,reflect_group,shift,recovered,restore,Travel.regroup,reflect_group]
  let H := group J (fun a => f s (T.old a))
  let b := move X p (d.sample (T.ask s) (s+k)+r)
  change b * H.E c * b =
    _ * (walk T.scheme X (T.ask s) k * H.E c * walk T.scheme X (T.ask s) k) * _
  have h : (move X p (s+r))ᴴ = move X p (s+r) := obs_star _ _
  rw [h]
  conv_lhs => lhs; lhs; rw [show b = _ from forward T X p d s k r]
  conv_lhs => rhs; rw [show b = _ from backward T X p d s k r]
  simp only [Matrix.mul_assoc]

#print axioms shifted
end MIPStar.GapFormal.ScalePrice.Passage
