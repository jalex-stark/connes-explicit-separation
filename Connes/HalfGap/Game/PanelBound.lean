import Connes.HalfGap.Base
import Connes.HalfGap.Game.Align
import Connes.HalfGap.Game.Chart
import Connes.HalfGap.Game.FieldFee
import Connes.HalfGap.Game.Limits
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.TileBound
import Connes.HalfGap.Game.TileMask
import Connes.HalfGap.Game.Translation
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.RampEndpoint

/-! Joint divisor 5218.376 applied to the 128 by 128 panel. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Panel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
open BridgeJoin (sq_nonnegative)
open ScalePrice.Passage
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Panel (Face word Charges fees Paid normal inverse side test11 normal_eq
  inverse_eq valid_normal valid_inverse)
open Incidence (Design Label)
open ScalePrice.Incidence (Pairing)
variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
    (Zed : Board Label A B ι κ) (v : ι × κ → ℂ)
    (J : Projectors A ι) (L : Projectors B κ)
    (M : Projectors B κ) (N : Projectors A ι)
    (R : Fin 3 → Projectors B κ) (H : Fin 3 → Projectors A ι)
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V) (d : Fiber P.twist T.ask T.scheme)
    (e : Fiber P.twist S.ask S.scheme) {δ : ℝ}
local notation "lSeed" => dataVector S.toTags (pvm lft Zed.row1) v
local notation "rSeed" => dataVector T.toTags (pvm rgt Zed.col1) v
local notation "lMove" => group Zed.row2 T.spin
local notation "rMove" => group Zed.col2 S.spin

lemma divide {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0.38562*p ≤
      (√(1-0.38562)*√(5453.195*(x/(2*16384)))+√(3120.52*(y/16384)))^2+
      0.38562*√(5453.195*(x/(2*16384)))^2) :
    0.38562/5218.376*p ≤ (x+y)/16384 := by
  have e := Connes.Dinur.HalfGap.recovery
    (x:=√(x/(2*16384))) (y:=√(y/16384))
    (by rw [sq_sqrt (by positivity),sq_sqrt (by positivity)])
    (by rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]) (sq_sqrt (by norm_num)) h
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity)] at e
  linarith only [e]

include d e in
theorem raw (h : Prior T.ask S.ask T.report S.report 0.38562) :
    0.38562/5218.376*N₂ v ≤ mass T S Zed v J L M N R H G P / 16384 := by
  have x := (squarePaid T S Zed v G P).hw
  have y := (data_paid T S Zed v J L M N R H).hw
  obtain ⟨l,r⟩ := branch_total T S Zed v
  apply divide x y
  apply North.north T.toTags S.toTags T.report S.report J L lMove rMove P.twist d e
    lSeed rSeed (ScalePrice.Tile.involution (F:=F)) h l r
    (by norm_num) (by norm_num) (by positivity)
  · rw [sq_sqrt (by positivity)]
    exact (square_cost T S Zed v G P).trans_eq (by ring)
  · exact sqrt_le_sqrt ((old_cost T S Zed v J L M N R H).trans_eq (by ring))

end MIPStar.GapFormal.HalfGap.Panel
end

/-! Actual uniform free game. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Tableau
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
open BridgeJoin (sq_nonnegative)
open BridgeHybrid (mismatch)
open ScalePrice.Travel
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Passage
open ScalePrice.Incidence (Pairing)
open Incidence (Design)
open ScalePrice.Panel (Face word test11 testD testM testJ testX)
open ScalePrice.Tableau (Role sum_role select_pair)
variable {Q W V I O A B C : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V)

lemma positiveA (x : AKey) : 0 < countA x := by cases x <;> simp [countA]

lemma positiveB (x : BKey) : 0 < countB x := by cases x <;> simp [countB]

/-- Exact ordered prompt pairs, with the two merged data readouts at 11. -/
def bad : AKey → BKey → A → B → Bool
  | .one, .one => test11 T S
  | .one, .two => Tile.disagree T.spin T.seed
  | .one, .three _ => Tile.disagree (fun a => Tile.fuse (word T S a)) T.seed
  | .two, .one => Tile.disagree S.seed S.spin
  | .two, .three _ => Tile.disagree (fun a => Tile.fuse (word T S a)) S.spin
  | .three i, .one => Tile.disagree S.seed (Tile.col G P (word S T) i)
  | .three i, .two => Tile.disagree T.spin (Tile.col G P (word S T) i)
  | .three i, .three _ => Tile.disagree (fun a => Tile.fuse (word T S a))
      (Tile.last G P (word S T) i)
  | .ask, .one => testD T
  | .ask, .mirror => testM T
  | .ask, .ref i => testJ T i
  | .two, .ref i => testX T i
  | .one, .ask => fun a b => testD S b a
  | .mirror, .ask => fun a b => testM S b a
  | .ref i, .ask => fun a b => testJ S i b a
  | .ref i, .two => fun a b => testX S i b a
  | _, _ => fun _ _ => false

/-- All aliases receive unit question weight. -/
def game : Game Alice Bob A B where
  w _ _ := 1
  w_nonneg _ _ := by norm_num
  V x y a b := !bad T S G P x.1 y.1 a b

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- The rejection predicate on the actual questions is the role comparison. -/
lemma reject_eq (x : Alice) (y : Bob) (a : A) (b : B) :
    Connes.Dinur.BridgeJoin.reject (game T S G P) x y a b = bad T S G P x.1 y.1 a b := by
  simp [BridgeJoin.reject,game]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- Compute total question weight from the two alphabet sizes. -/
lemma total : (game T S G P).total = 128*128 := by
  simp only [Game.total,game,sum_const,card_univ,nsmul_eq_mul,sizeA,sizeB,mul_one]
  norm_num

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- The physical question law is independent and uniform. -/
lemma free : Power.Free (game T S G P) := by
  intro x y
  rw [Game.μ,total]
  simp only [game,Draw.uniform,sizeA,sizeB]
  norm_num

end MIPStar.GapFormal.HalfGap.Tableau
end

/-! Regroup ordered prompt masses using integer weights. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Tableau
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
open BridgeHybrid (mismatch)
open ScalePrice.Travel
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Passage
open ScalePrice.Incidence (Pairing)
open Incidence (Design)
open ScalePrice.Panel (Face word test11 testD testM testJ testX)
open ScalePrice.Tableau (Role sum_role select_pair)

/-- Sum the costs of one row using Bob's role multiplicities. -/
def columns (u : AKey → BKey → ℝ) (x : AKey) :=
  9*u x .one + 27*u x .two + 27*u x (.three ()) + 32*u x .ask + 15*u x .mirror +
  6*∑ i, u x (.ref i)

/-- Sum ordered prompt costs with both players' multiplicities. -/
def ordered (u : AKey → BKey → ℝ) :=
  ∑ x, ∑ y, (countA x:ℝ)*(countB y:ℝ)*u x y

/-- Collect the contribution of a fixed Alice role. -/
lemma pay_columns (u : AKey → BKey → ℝ) (x : AKey) :
    ∑ y, (countA x:ℝ)*(countB y:ℝ)*u x y = countA x * columns u x := by
  simp only [mul_assoc,← mul_sum]
  congr 1
  rw [sum_role]
  norm_num [Fintype.sum_unique,columns,countB,← mul_sum]

/-- Expand the outer role sum using Alice's multiplicities. -/
lemma pay_rows (u : AKey → BKey → ℝ) :
    ordered u = (8*columns u .one + 18*columns u .two +
      64*(U Label).E (fun i => columns u (.three i)) + 18*columns u .ask +
      8*columns u .mirror + 4*∑ i, columns u (.ref i)) := by
  simp only [ordered,pay_columns]
  rw [sum_role]
  simp only [countA,Nat.cast_ofNat,Draw.E,Draw.uniform,Label,
    Fintype.card_fun,ZMod.card,Fintype.card_fin,← mul_sum,Nat.cast_one]
  ring

end MIPStar.GapFormal.HalfGap.Tableau
end

/-! A uniform finite codomain for all prompt comparisons. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Tableau
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
open BridgeJoin (sq_nonnegative)
open BridgeHybrid (mismatch)
open ScalePrice.Travel
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Passage
open ScalePrice.Incidence (Pairing)
open Incidence (Design)
open ScalePrice.Panel (Face word test11 testD testM testJ testX)
open ScalePrice.Tableau (Role sum_role select_pair)
variable {Q W V I O A B C : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V)
open ScalePrice.Tableau (Equivalent code revCode ignore tilecode)

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- Find a finite comparison code for every pair of roles. -/
lemma coded (x : AKey) (y : BKey) : Equivalent (bad T S G P x y) := by
  cases x <;> cases y
  · exact code (ticket S.toTags S.report) (ticket T.toTags T.report)
  · exact tilecode T.spin T.seed
  · rename_i t
    exact tilecode (fun a => Tile.fuse (word T S a)) T.seed
  · exact revCode (fun a => ((S.label a).1,S.old a)) (fun b => (S.ask (S.seed b),S.answer b))
  · exact ignore
  · exact ignore
  · exact tilecode S.seed S.spin
  · exact ignore
  · rename_i t
    exact tilecode (fun a => Tile.fuse (word T S a)) S.spin
  · exact ignore
  · exact ignore
  · rename_i t
    exact code (fun a => T.scheme.block t (T.spin a)) (fun b => T.scheme.block t (T.twin b).2)
  · rename_i i
    exact tilecode S.seed (Tile.col G P (word S T) i)
  · rename_i i
    exact tilecode T.spin (Tile.col G P (word S T) i)
  · rename_i i t
    exact tilecode (fun a => Tile.fuse (word T S a)) (Tile.last G P (word S T) i)
  · exact ignore
  · exact ignore
  · exact ignore
  · exact code (fun a => ((T.label a).1,T.old a)) (fun b => (T.ask (T.seed b),T.answer b))
  · exact ignore
  · exact ignore
  · exact ignore
  · exact code T.label T.twin
  · rename_i t
    exact code (fun a => T.scheme.test t (T.label a)) (fun b => T.scheme.ref t (T.twin b))
  · exact ignore
  · exact ignore
  · exact ignore
  · exact revCode S.label S.twin
  · exact ignore
  · exact ignore
  · exact ignore
  · rename_i i
    exact revCode (fun a => S.scheme.block i (S.spin a)) (fun b => S.scheme.block i (S.twin b).2)
  · exact ignore
  · rename_i i
    exact revCode (fun a => S.scheme.test i (S.label a)) (fun b => S.scheme.ref i (S.twin b))
  · exact ignore
  · exact ignore

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype B] [Fintype C] in
/-- The free game has a common finite comparison alphabet. -/
theorem comparison : Comparison (game T S G P) := by
  choose l r w using coded T S G P
  refine ⟨A → Bool,inferInstance,fun x y => l x.1 y.1,fun x y => r x.1 y.1,?_⟩
  intro x y a b
  simp only [game,Bool.not_eq_true',w]

end MIPStar.GapFormal.HalfGap.Tableau
end

/-! Integer-weighted fee on the actual prompt tests. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Tableau
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
open BridgeJoin (sq_nonnegative)
open BridgeHybrid (mismatch)
open ScalePrice.Travel
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Passage
open ScalePrice.Incidence (Pairing)
open Incidence (Design)
open ScalePrice.Panel (Face word test11 testD testM testJ testX)
open ScalePrice.Tableau (Role sum_role select_pair)
variable {Q W V I O A B C : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (v : ι × κ → ℂ) (M : AKey → Projectors A ι) (N : BKey → Projectors B κ)

/-- Restrict the prompt measurements to the square rows and columns. -/
def board : Board Label A B ι κ where
  row1 := M .one
  row2 := M .two
  row3 i := M (.three i)
  col1 := N .one
  col2 := N .two
  col3 := N (.three ())

/-- Actual event cost at an ordered pair of roles. -/
def fee (x : AKey) (y : BKey) := event v (M x) (N y) (bad T S G P x y)

/-- Weighted panel loss for the extracted measurements. -/
def due := Panel.mass T S (board M N) v (M .ask) (N .ask) (N .mirror) (M .mirror)
  (fun i => N (.ref i)) (fun i => M (.ref i)) G P

/-- An unused prompt pair costs zero. -/
lemma unused (m : Projectors A ι) (n : Projectors B κ) :
    event v m n (fun _ _ => false) = 0 := by simp [event]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the first row. -/
lemma column0 : columns (fee T S G P v M N) .one =
    9*event v (M .one) (N .one) (test11 T S) +
    27*event v (M .one) (N .two) (Tile.disagree T.spin T.seed) +
    27*event v (M .one) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) T.seed) +
    32*event v (M .one) (N .ask) (fun a b => testD S b a) := by
  change 9*event v (M .one) (N .one) (test11 T S) +
    27*event v (M .one) (N .two) (Tile.disagree T.spin T.seed) +
    27*event v (M .one) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) T.seed) +
    32*event v (M .one) (N .ask) (fun a b => testD S b a) +
    15*event v (M .one) (N .mirror) (fun _ _ => false) +
    6*(∑ j : Fin 3, event v (M .one) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the second row. -/
lemma column1 : columns (fee T S G P v M N) .two =
    9*event v (M .two) (N .one) (Tile.disagree S.seed S.spin) +
    27*event v (M .two) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) S.spin) +
    6*(∑ i, event v (M .two) (N (.ref i)) (testX T i)) := by
  change 9*event v (M .two) (N .one) (Tile.disagree S.seed S.spin) +
    27*event v (M .two) (N .two) (fun _ _ => false) +
    27*event v (M .two) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) S.spin) +
    32*event v (M .two) (N .ask) (fun _ _ => false) +
    15*event v (M .two) (N .mirror) (fun _ _ => false) +
    6*(∑ i, event v (M .two) (N (.ref i)) (testX T i)) = _
  simp only [unused,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for a labeled third row. -/
lemma column2 (i : Label) : columns (fee T S G P v M N) (.three i) =
    9*event v (M (.three i)) (N .one) (Tile.disagree S.seed (Tile.col G P (word S T) i)) +
    27*event v (M (.three i)) (N .two) (Tile.disagree T.spin (Tile.col G P (word S T) i)) +
    27*event v (M (.three i)) (N (.three ()))
      (Tile.disagree (fun a => Tile.fuse (word T S a)) (Tile.last G P (word S T) i)) := by
  change 9*event v (M (.three i)) (N .one) (Tile.disagree S.seed (Tile.col G P (word S T) i)) +
    27*event v (M (.three i)) (N .two) (Tile.disagree T.spin (Tile.col G P (word S T) i)) +
    27*event v (M (.three i)) (N (.three ()))
      (Tile.disagree (fun a => Tile.fuse (word T S a)) (Tile.last G P (word S T) i)) +
    32*event v (M (.three i)) (N .ask) (fun _ _ => false) +
    15*event v (M (.three i)) (N .mirror) (fun _ _ => false) +
    6*(∑ j : Fin 3, event v (M (.three i)) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the joint question. -/
lemma column3 : columns (fee T S G P v M N) .ask =
    9*event v (M .ask) (N .one) (testD T) +
    15*event v (M .ask) (N .mirror) (testM T) +
    6*(∑ i, event v (M .ask) (N (.ref i)) (testJ T i)) := by
  change 9*event v (M .ask) (N .one) (testD T) +
    27*event v (M .ask) (N .two) (fun _ _ => false) +
    27*event v (M .ask) (N (.three ())) (fun _ _ => false) +
    32*event v (M .ask) (N .ask) (fun _ _ => false) +
    15*event v (M .ask) (N .mirror) (testM T) +
    6*(∑ i, event v (M .ask) (N (.ref i)) (testJ T i)) = _
  simp only [unused,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the mirror question. -/
lemma column4 : columns (fee T S G P v M N) .mirror =
    32*event v (M .mirror) (N .ask) (fun a b => testM S b a) := by
  change 9*event v (M .mirror) (N .one) (fun _ _ => false) +
    27*event v (M .mirror) (N .two) (fun _ _ => false) +
    27*event v (M .mirror) (N (.three ())) (fun _ _ => false) +
    32*event v (M .mirror) (N .ask) (fun a b => testM S b a) +
    15*event v (M .mirror) (N .mirror) (fun _ _ => false) +
    6*(∑ j : Fin 3, event v (M .mirror) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero,zero_add]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for a reference question. -/
lemma column5 (i : Fin 3) : columns (fee T S G P v M N) (.ref i) =
    27*event v (M (.ref i)) (N .two) (fun a b => testX S i b a) +
    32*event v (M (.ref i)) (N .ask) (fun a b => testJ S i b a) := by
  change 9*event v (M (.ref i)) (N .one) (fun _ _ => false) +
    27*event v (M (.ref i)) (N .two) (fun a b => testX S i b a) +
    27*event v (M (.ref i)) (N (.three ())) (fun _ _ => false) +
    32*event v (M (.ref i)) (N .ask) (fun a b => testJ S i b a) +
    15*event v (M (.ref i)) (N .mirror) (fun _ _ => false) +
    6*(∑ j : Fin 3, event v (M (.ref i)) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero,zero_add]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- The weighted role sum equals the panel mass. -/
lemma collect :
    ordered (fee T S G P v M N) = due T S G P v M N := by
  rw [pay_rows]
  simp only [column0,column1,column2,column3,column4,column5,
    Draw.add,Draw.scale,sum_add_distrib,← mul_sum]
  simp only [due,Panel.mass,Panel.subtotal,Panel.squareMass,Panel.amountA,Panel.amountB,Panel.score,
    Panel.localA,Panel.localB,ScalePrice.Panel.Charges.due,
    ScalePrice.Panel.normal,ScalePrice.Panel.inverse,
    Tile.e12,Tile.e13,Tile.e21,Tile.e23,Tile.e31,Tile.e32,Tile.e33,board,word]
  ring

end MIPStar.GapFormal.HalfGap.Tableau
end

/-! From the prompt identity to the independent free letter gap. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Tableau
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
open BridgeJoin (sq_nonnegative)
open BridgeHybrid (mismatch)
open ScalePrice.Travel
open ScalePrice.Channel (Actor)
open ScalePrice.Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open ScalePrice.Passage
open ScalePrice.Incidence (Pairing)
open Incidence (Design)
open ScalePrice.Panel (Face word test11 testD testM testJ testX)
open ScalePrice.Tableau (Role sum_role select_pair)
variable {Q W V I O A B C : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (v : ι × κ → ℂ) (M : AKey → Projectors A ι) (N : BKey → Projectors B κ)
variable (d : Fiber P.twist T.ask T.scheme) (e : Fiber P.twist S.ask S.scheme)
    (X : Alice → Projectors A ι) (Y : Bob → Projectors B κ)

include d e in
/-- Lower bound the normalized weighted loss for fixed aliases. -/
lemma fixed_lower (h : Prior T.ask S.ask T.report S.report 0.38562) :
    0.38562/5218.376*N₂ v ≤ ordered (fee T S G P v M N) / (128*128) := by
  rw [collect]
  have a : 0.38562/5218.376*N₂ v ≤ due T S G P v M N / 16384 :=
    Panel.raw T S (board M N) v (M .ask) (N .ask) (N .mirror) (M .mirror)
      (fun i => N (.ref i)) (fun i => M (.ref i)) G P d e h
  linarith only [a]

/-- Rejection event for the actual pair of questions. -/
def actual (x : Alice) (y : Bob) :=
  event v (X x) (Y y) (bad T S G P x.1 y.1)

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Compute the free game loss as a uniform mean of the rejection events. -/
lemma bookkeeping :
    GapFormal.loss (game T S G P) X Y v =
    (∑ x, ∑ y, actual T S G P v X Y x y) / (128*128) := by
  simp only [GapFormal.loss,GapFormal.avg,Game.μ,total,actual,
    show ∀ x y, (game T S G P).w x y = 1 from fun _ _ => rfl,
    show ∀ x y, BridgeJoin.reject (game T S G P) x y = bad T S G P x.1 y.1 from
      fun x y => funext fun a => funext (reject_eq T S G P x y a),
    ← mul_sum,div_eq_inv_mul,mul_one]

include d e in
/-- Extend the lower bound to arbitrary dependence on the visible aliases. -/
lemma general (h : Prior T.ask S.ask T.report S.report 0.38562) :
    0.38562/5218.376*N₂ v ≤ GapFormal.loss (game T S G P) X Y v := by
  rw [bookkeeping]
  obtain ⟨i,j,a⟩ := select_pair countA countB positiveA positiveB (actual T S G P v X Y)
  refine (fixed_lower T S G P v (fun x => X ⟨x,i x⟩) (fun y => Y ⟨y,j y⟩) d e h).trans ?_
  exact div_le_div_of_nonneg_right a (by norm_num)
variable [Nonempty A] [Nonempty B]

include d e in
/-- The finite gap is at least the old gap divided by 5218.376. -/
theorem finite (h : Prior T.ask S.ask T.report S.report 0.38562) :
    (game T S G P).qValue ≤ 1-0.38562/5218.376 :=
  ScalePrice.First.Slot.pvm_bound _ (by rw [total]; norm_num) (by norm_num)
    (fun w X Y => general T S G P w d e X Y h)

end MIPStar.GapFormal.HalfGap.Tableau
end

/-! costfree.tex and costpacked.tex. The three blocks cover the kernel. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Sampler
open Connes.Dinur Connes.Dinur.BridgePath
open ScalePrice.Incidence (Pairing Plane)
open Incidence (Design Label)
open ScalePrice.Travel (Scheme)
open ScalePrice.Passage (Fiber)
open Finset
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

/-- A fixed question gives an affine fiber. A block restriction only needs the preceding outputs.
All fields use the full seed space with zero padding. -/
structure Plan (F Q V : Type) [Field F] [AddCommGroup V] [Module F V] where
  ask : V → Q
  head : Fin 3 → Q → Q
  piece : Fin 3 → V →ₗ[F] V
  kern : Q → V →ₗ[F] V
  cut : Fin 3 → Q → V →ₗ[F] V
  base : Q → V
  split : ∀ q s, piece 0 (kern q s) + piece 1 (kern q s) + piece 2 (kern q s) = kern q s
  project : ∀ q s, kern q (kern q s) = kern q s
  localize : ∀ q i s, kern q (piece i s) = cut i (head i q) s
  subset : ∀ i o s, piece i (cut i o s) = cut i o s
  stable : ∀ s k, ask (s + kern (ask s) k) = ask s
  section_eq : ∀ s, base (ask s) + kern (ask s) s = s
  earlier : ∀ s i k, head i (ask (s + piece i k)) = head i (ask s)
variable {F Q V : Type} [Field F] [AddCommGroup V] [Module F V]
    (L : Plan F Q V)

/-- Sample from the affine fiber using a base point and a kernel vector. -/
def draw (q : Q) (k : V) := L.base q + L.kern q k

/-- Rewrite a sample on the fiber of an existing seed as a translation. -/
lemma coupling (s k : V) : draw L (L.ask s) (s+k) = s + L.kern (L.ask s) k := by
  rw [draw,map_add,← add_assoc,L.section_eq]

/-- Split the adaptive kernel into contributions from three blocks. -/
lemma block_sum (q : Q) (s : V) :
    L.kern q s = L.cut 0 (L.head 0 q) (L.kern q s) +
      L.cut 1 (L.head 1 q) (L.kern q s) + L.cut 2 (L.head 2 q) (L.kern q s) := by
  rw [← L.localize,← L.localize,← L.localize,← map_add,← map_add,L.split,L.project]

end MIPStar.GapFormal.HalfGap.Sampler
end

/-! costcircuit.tex. Comparing whole blocks including zero pivot positions. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Sampler
open Connes.Dinur Connes.Dinur.BridgePath
open ScalePrice.Incidence (Pairing Plane)
open Incidence (Design Label)
open ScalePrice.Travel (Scheme)
open ScalePrice.Passage (Fiber)
open Finset
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
variable {F Q V : Type} [Field F] [AddCommGroup V] [Module F V]
    (L : Plan F Q V)
variable [CharP F 2] (P : Pairing F V)

/-- Reference reading of a seed block (sec:packing). -/
def tag (i : Fin 3) (z : Q × V) := (L.head i z.1,P.pull (L.piece i) z.2)

/-- Joint reading using the adaptive restriction at a question (sec:packing). -/
def reply (i : Fin 3) (z : Q × V) := (z.1,P.pull (L.cut i z.1) z.2)

/-- Agreement on a full block implies agreement after restriction (sec:packing). -/
lemma restrict {u w : V} (i : Fin 3) (o : Q)
    (h : P.pull (L.piece i) u = P.pull (L.piece i) w) :
    P.pull (L.cut i o) u = P.pull (L.cut i o) w := by
  apply P.injective
  funext k
  have a := congrArg (fun z => P.twist.bit z (L.cut i o k)) h
  simp only [P.pulled,L.subset] at a
  simpa only [P.pulled] using a

/-- The three compatible restricted readings determine the full pullback (sec:packing). -/
lemma together (q : Q) (u w : V)
    (h : ∀ i, P.pull (L.cut i (L.head i q)) u = P.pull (L.piece i) w) :
    P.pull (L.kern q) u = P.pull (L.kern q) w := by
  apply P.injective
  funext k
  have e (i : Fin 3) (k : V) :
      P.twist.bit u (L.cut i (L.head i q) k) = P.twist.bit w (L.piece i k) := by
    rw [← P.pulled,h,P.pulled]
  rw [P.pulled,P.pulled]
  conv_lhs => rw [block_sum]
  rw [P.twist.right,P.twist.right,e,e,e]
  rw [← P.twist.right,← P.twist.right,L.split]
variable [DecidableEq V]

/-- All four non-square comparisons in an old orientation use the same padded words
(sec:packing). -/
def scheme : Scheme Q V where
  mark q u k := P.twist.bit u (L.kern q k)
  linear q u := (P.twist.right u).comp (L.kern q).toAddMonoidHom
  test := tag L P
  ref := reply L P
  block i := P.pull (L.piece i)
  bad i u z := decide (P.pull (L.cut i z.1) u ≠ z.2)
  combine z u e := by
    simp only [tag,decide_eq_false_iff_not,not_not] at e
    funext k
    have a := congrArg (fun x => P.twist.bit x k) (together L P z.1 u z.2 e)
    simpa only [P.pulled] using a
  agree i z u h := by
    simp only [reply,decide_eq_false_iff_not,not_not]
    exact restrict L P i z.1 h

/-- Package the adaptive sampler as a fiber with the required phase comparisons (sec:packing). -/
def fiber : Fiber P.twist L.ask (scheme L P) where
  sample := draw L
  factor s k u := by rw [coupling,P.twist.right]; rfl

end MIPStar.GapFormal.HalfGap.Sampler
end
