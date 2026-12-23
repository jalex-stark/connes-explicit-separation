import Connes.HalfGap.Base
import Connes.HalfGap.Game.Align
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.Chart
import Connes.HalfGap.Game.ChipPattern
import Connes.HalfGap.Game.ChipProducts
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FieldFee
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.Limits
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Game.PanelBound
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.WideCoarse

/-! Field counts for the board and each padded prompt and reply. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open ScalePrice.Feed.Width (unit pair vec arr geo)
variable {F : Type} [Fintype F]

lemma flags : Width F (Flags F) 310 :=
  ((arr 153).pair (arr 153)).pair ((unit.pair unit).pair (unit.pair unit))

lemma vault : Width F (Vault F) 1037 :=
  ((unit.pair unit).pair (unit.pair unit)).pair (flags.pair (geo.pair (unit.pair unit)))

lemma board : Width F (Board F) 17560558 := vault.vec (Fintype.card_fin 16934)

lemma prompt : Width F (Prompt F) 878 :=
  (unit.pair unit).pair (((arr 153).pair (unit.pair unit)).pair geo)

lemma answer : Width F (Answer F) 460 := arr 460

lemma receipt : Width F (Triple F) 3 := (unit.pair unit).pair unit

end MIPStar.GapFormal.HalfGap.Feed
end

/-! Exact variance of the cost of one word, centering within each role. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal Finset
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {X : Type} [Fintype X] [Nonempty X]
    {H D : Type} [Fintype H] [Fintype D]
    {p : Draw H} {z : D → H → X}

def avg (w : X → ℕ) := (U X).E (fun x => (w x:ℝ))

def var (w : X → ℕ) := (U X).E (fun x => (w x-avg w)^2)

omit [Fintype D] in
lemma cross_var (l : Letters p z) (w : D → X → ℕ) (i j : D) :
    p.E (fun u => (w i (z i u)-avg (w i))*(w j (z j u)-avg (w j))) =
      if i = j then var (w i) else 0 := by
  by_cases k : i = j
  · subst j
    rw [if_pos rfl]
    simp only [← pow_two,var]
    exact l.one i (fun x => (w i x-avg (w i))^2)
  rw [if_neg k,l.two i j k (fun a b => (w i a-avg (w i))*(w j b-avg (w j)))]
  simp only [Draw.scale,Draw.sub,Draw.const,avg,sub_self,mul_zero]

lemma var_sum (l : Letters p z) (w : D → X → ℕ) :
    p.E (fun u => ((↑(∑ i, w i (z i u)) : ℝ) - ∑ i, avg (w i))^2) =
      ∑ i, var (w i) := by
  have k := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => cross_var l w i j
  simp only [sum_ite_eq,mem_univ,if_true,← mul_sum,← sum_mul,← p.sum] at k
  simpa only [pow_two,Nat.cast_sum,sum_sub_distrib] using k

omit [Field F] [DecidableEq F] in
lemma totals (q : Fintype.card F = 128) (a : Layout F) (c : Color) (m : Bit → ℝ) :
    (∑ i, m (role a c i)) = 268435456*((m 0 + m 1)/2) := by
  have e : (∑ i, m (role a c i)) =
      (∑ i, if role a c i = 0 then m 0 else 0) +
      ∑ i, if role a c i = 1 then m 1 else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases (by decide : ∀ t : Bit, t = 0 ∨ t = 1) (role a c i) with b|b <;> simp [b]
  have d (v : Bit) : (univ.filter fun i => role a c i = v).card = 134217728 := by
    have t := role_balance a c v
    rw [area_card q] at t
    omega
  rw [e,← sum_filter,← sum_filter,sum_const,sum_const,d,d,nsmul_eq_mul,nsmul_eq_mul]
  norm_num
  ring

end MIPStar.GapFormal.HalfGap
end

/-! Chebyshev estimate at the two record thresholds. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal Finset
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
variable {F : Type} [Field F] [Fintype F]
    {X : Type} [Fintype X] [Nonempty X]
    (d : Projection F F X) (a : Layout F) (w : Bit → X → ℕ)

def load (v : Vertex F) : ℕ :=
  ∑ i : Area F, w (role a v.1 i) (word d v.2 i)

def under (n : ℕ) (v : Vertex F) : Prop := 16934*load d a w v ≤ n

def tail (n : ℕ) (m v : ℝ) :=
  v/(268435456*(n/(16934*268435456)-m)^2)

theorem load_var (q : Fintype.card F = 128) (c : Color) {m v : ℝ}
    (hm : (avg (w 0)+avg (w 1))/2 = m) (hv : (var (w 0)+var (w 1))/2 = v) :
    (U (Quad F)).E (fun z => ((load d a w (c,z) : ℝ)-268435456*m)^2) = 268435456*v := by
  have l := var_sum (independent d) (fun i => w (role a c i))
  rw [totals q a c (fun i => avg (w i)),totals q a c (fun i => var (w i)),hm,hv] at l
  exact l

theorem upper_tail (q : Fintype.card F = 128) {n : ℕ} {m v : ℝ}
    (hm : (avg (w 0)+avg (w 1))/2 = m) (hv : (var (w 0)+var (w 1))/2 = v)
    (h : m < n/(16934*268435456)) :
    (U (Vertex F)).E (pastLimit (under d a w n)) ≤ tail n m v := by
  have pos : 0 < n/(16934*268435456)-m := sub_pos.mpr h
  have e : tail n m v * (268435456*(n/(16934*268435456)-m))^2 = 268435456*v := by
    unfold tail
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    ring
  apply le_of_mul_le_mul_right _ (by positivity :
    0 < (268435456*(n/(16934*268435456)-m))^2)
  rw [e,← Draw.scale',ScalePrice.Wire.uniform_prod,← (U Color).const (268435456*v)]
  apply Draw.mono
  intro c
  rw [← load_var d a w q c hm hv]
  apply Draw.mono
  intro z
  unfold pastLimit under
  split
  · rw [zero_mul]
    exact sq_nonneg _
  next l =>
    rw [one_mul]
    apply pow_le_pow_left₀ (by positivity)
    have r : (n:ℝ) ≤ 16934*load d a w (c,z) := by exact_mod_cast (not_le.mp l).le
    linarith only [r]

end MIPStar.GapFormal.HalfGap
end

/-! Cell and pair allowances and the two exact within-role variances. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal Finset
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open ScalePrice.Tableau (Role sum_role)
open Tableau

def cells {L : Type} : Role L → ℕ
  | .one => 25234
  | .two => 2074
  | .three _ => 2074
  | .ask => 2375
  | .mirror => 1915
  | .ref j => if j = 0 then 1053 else if j = 1 then 1546 else 4308

def pairs {L : Type} : Role L → ℕ
  | .one => 11129
  | .two => 0
  | .three _ => 0
  | .ask => 0
  | .mirror => 0
  | .ref j => if j = 0 then 516 else if j = 1 then 600 else 1680

def onWord (x : AKey → ℕ) (y : BKey → ℕ) (i : Bit) (j : Alice) :=
  if i = 0 then x j.1 else y (across j).1

abbrev allCells := onWord cells cells

abbrev allPairs := onWord pairs pairs

lemma mean_away (x : AKey → ℕ) (y : BKey → ℕ) :
    avg (onWord x y 1) = avg (fun j : Bob => y j.1) := by
  simp only [avg,onWord,one_ne_zero,if_false]
  exact ScalePrice.Wire.uniform_equiv across (fun j => (y j.1:ℝ))

lemma var_away (x : AKey → ℕ) (y : BKey → ℕ) :
    var (onWord x y 1) = var (fun j : Bob => y j.1) := by
  rw [var,var,mean_away]
  simp only [onWord,one_ne_zero,if_false]
  exact ScalePrice.Wire.uniform_equiv across
    (fun j => (y j.1-avg (fun z : Bob => y z.1))^2)

theorem cells_stats :
    (avg (allCells 0)+avg (allCells 1))/2 = 942907/256 ∧
    (var (allCells 0)+var (allCells 1))/2 = 1090670182179/32768 := by
  unfold allCells
  rw [mean_away,var_away]
  simp only [var,avg,onWord,if_true,Draw.E,Draw.uniform,sizeA,sizeB,← mul_sum,
    Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_role]
  norm_num [cells,countA,countB,Label,Fintype.card_fun,ZMod.card,Fin.sum_univ_three,
    show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide]

theorem pairs_stats :
    (avg (allPairs 0)+avg (allPairs 1))/2 = 217153/256 ∧
    (var (allPairs 0)+var (allPairs 1))/2 = 250204469871/32768 := by
  unfold allPairs
  rw [mean_away,var_away]
  simp only [var,avg,onWord,if_true,Draw.E,Draw.uniform,sizeA,sizeB,← mul_sum,
    Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_role]
  norm_num [pairs,countA,countB,Label,Fintype.card_fun,ZMod.card,Fin.sum_univ_three,
    show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide]

end MIPStar.GapFormal.HalfGap
end

/-! Probability of overflow of at least one local budget. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal Finset
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
variable {F : Type} [Field F] [Fintype F]
    (d : Projection F F Tableau.Alice) (a : Layout F)

def withinBudget (v : Vertex F) :=
  under d a allCells 16966324826223844 v ∧ under d a allPairs 6826594914434973 v

theorem rare (q : Fintype.card F = 128) : Rare (withinBudget d a) := by
  have t := upper_tail d a allCells q (n:=16966324826223844)
    cells_stats.1 cells_stats.2 (by norm_num)
  have u := upper_tail d a allPairs q (n:=6826594914434973)
    pairs_stats.1 pairs_stats.2 (by norm_num)
  have e := Connes.Dinur.HalfGap.packing (t:=2*(U (Vertex F)).E
      (pastLimit (under d a allCells 16966324826223844)))
    (u:=2*(U (Vertex F)).E (pastLimit (under d a allPairs 6826594914434973)))
    (by norm_num [tail] at t ⊢; linarith only [t])
    (by norm_num [tail] at u ⊢; linarith only [u])
  unfold Rare
  refine le_trans ?_ e
  rw [← mul_add,← Draw.add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Draw.mono
  intro v
  unfold withinBudget pastLimit
  split_ifs <;> norm_num; tauto

end MIPStar.GapFormal.HalfGap
end

/-! The free game on the common alphabet for the position-dependent role choice. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open ScalePrice.Incidence (Pairing)
open Incidence (Design)
open Tableau (across Alice Bob)
set_option maxRecDepth 2048

structure Front (F : Type) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] where
  r : Root F
  e : Frame F
  c : Check
  d : Control F
  G : Design F (Board F)
  p : Pairing F (Board F)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (w : Front F)

abbrev Raw (F : Type) := StagePlay.Answer (Query F) (Board F) (Reply F)

abbrev Book (F K : Type) := Area K → Raw F

namespace Front

def read := report w.r w.e w.c w.d

def base := StagePlay.free w.G w.p (plan w.d false) (plan w.d true)
  (w.read false) (w.read true)

def square : Game Alice Alice (Raw F) (Raw F) := aliasGame across w.base

lemma free : Power.Free w.square := Power.uniform _

lemma total : w.square.total ≠ 0 :=
  (Connes.Dinur.BridgeJoin.free_total _).trans_ne one_ne_zero

lemma comparison : Comparison w.square := alias_cmp _ (Tableau.comparison _ _ _ _)

theorem honest : Mirrors w.square.V :=
  alias_mirrors across (StagePlay.honest w.G w.p (plan w.d false) (plan w.d true)
    (w.read false) (w.read true) (intermediate w.r w.e w.c w.d)
    (pieces w.d false) (pieces w.d true) (reads w.r w.e w.c w.d)
    (joint_mirrors w.r w.e w.c w.d w.G.q))

def Good : Prop := (intermediate w.r w.e w.c w.d).qValue ≤ 1-0.38562

theorem finite (h : w.Good) : w.square.qValue ≤ 1-0.38562/5218.376 :=
  (alias_le across (Tableau.free _ _ _ _)).trans (StagePlay.finite w.G w.p
    (plan w.d false) (plan w.d true) (w.read false) (w.read true)
    (intermediate w.r w.e w.c w.d) (prior w.r w.e w.c w.d)
    (reads w.r w.e w.c w.d) (nonzero w.r w.e w.c w.d) h)

end Front
end MIPStar.GapFormal.HalfGap.Feed
end

/-! Three blocks per multiplier and side, with no unused entries. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

/-- Put the coordinate axes in cyclic order. -/
def cycle : Axis ≃ Fin 17 :=
  Fintype.equivOfCardEq (by rw [Wiring.axes,Fintype.card_fin])

def shift (i : Axis) (k : Fin 9) : Axis :=
  cycle.symm ⟨((cycle i).val+k.val)%17,Nat.mod_lt _ (by decide)⟩

lemma move_eq (i : Axis) (k : Fin 9) :
    (cycle (shift i k)).val = ((cycle i).val+k.val)%17 := by
  simp [shift]

def join (z : Axis × Fin 9) : Sym2 Axis := Sym2.mk (z.1,shift z.1 z.2)

/-- The oriented distance at most eight selects exactly one order for each monomial. -/
lemma join_inj : Function.Injective join := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  change Sym2.mk (i,shift i k) = Sym2.mk (j,shift j l) at h
  rcases Sym2.eq_iff.mp h with ⟨rfl,e⟩|⟨c,e⟩
  · have t := congrArg (fun a => (cycle a).val) e
    simp only [move_eq] at t
    have : k = l := by omega
    rw [this]
  have h₁ := congrArg (fun a => (cycle a).val) c
  have h₂ := congrArg (fun a => (cycle a).val) e
  simp only [move_eq] at h₁ h₂
  have u : i = j := cycle.injective (by omega)
  have z : k = l := by omega
  rw [u,z]

def orient : Axis × Fin 9 ≃ Sym2 Axis :=
  Equiv.ofBijective join ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨join_inj,by rw [Fintype.card_prod,Wiring.axes,Fintype.card_fin,Wiring.pairs]⟩)

def left (s : Sym2 Axis) := shift (orient.symm s).1 (orient.symm s).2

def right (s : Sym2 Axis) := (orient.symm s).1

lemma mon_eq (x : Axis → F) (j : Sym2 Axis) :
    Power.mon x j = x (right j) * x (left j) := by
  obtain ⟨z,rfl⟩ := orient.surjective j
  rw [left,right,Equiv.symm_apply_apply]
  rfl

def trio : Fin 3 × Fin 3 ≃ Fin 9 :=
  Fintype.equivOfCardEq (by simp)

def entry (i : Axis) (k : Fin 3) (j : Fin 3) := orient (i,trio (k,j))

lemma at_col (i : Axis) (k : Fin 3) (j : Fin 3) : right (entry i k j) = i := by
  simp [right,entry]
end MIPStar.GapFormal.HalfGap.Cable
end

/-! Frobenius chains at the shared points. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
variable [CharP F 2] (p : X → Fin 3 → F) (u : X → Fin 18 → F)

/-- Three Frobenius towers together with one common factor. -/
def stripe : Bank F X where
  I := Fin 18
  val x i := Fin.cases (u x i) (fun j => frob F i (p x j))

lemma successor (i : Fin 17) (x : F) :
    frob F i.succ x = (frob F i.castSucc x)^2 := by
  simp only [frob,iterateFrobenius_def,Fin.val_succ,Fin.val_castSucc,pow_succ,pow_mul]

/-- All gates of one stripe are forced in increasing exponent order. -/
theorem pinned (k : ∀ j, Seen a (fun x => p x j)) (h : ∀ i, Seen a (fun x => u x i)) :
    Pins a (stripe p u) := by
  choose φ hφ g using k
  choose ψ hψ t using h
  let E (i : Fin 18) (j : Fin 3) (z : a.I ⊕ Fin 18 → Chunk F) : F :=
    Fin.cases (φ j (z ∘ Sum.inl)) (fun l => (z (.inr l.castSucc) j.succ)^2) i
  let R (i : Fin 18) (b : Fin 4) (z : a.I ⊕ Fin 18 → Chunk F) : F :=
    Fin.cases (ψ i (z ∘ Sum.inl)) (fun j => E i j z) b
  have c (i b) : Formula (R i b) := by
    cases b using Fin.cases with
    | zero => exact (hψ _).reindex _
    | succ j =>
      cases i using Fin.cases with
      | zero => exact (hφ _).reindex _
      | succ l => exact Formula.sq (Sum.inr l.castSucc : a.I ⊕ Fin 18) j.succ
  let r : Rules F (a.I ⊕ Fin 18) (Fin 18) := {
    err := fun i b z => z (.inr i) b - R i b z
    safe := fun i b => (Formula.read _ b).sub (c i b) }
  refine ⟨r,fun x z hz => ?_⟩
  have w (i) : R i 0 z = u x i := by simp [R,hz,t]
  have b (j) : E 0 j z = frob F 0 (p x j) := by
    simp [E,hz,g,frob]
  have f (i : Fin 17) (j : Fin 3)
      (d : z (.inr i.castSucc) j.succ = frob F i.castSucc (p x j)) :
      E i.succ j z = frob F i.succ (p x j) := by
    simp [E,d,successor]
  constructor
  · intro H
    have D (i : Fin 18) (k : Fin 4) : z (.inr i) k = R i k z := sub_eq_zero.mp (H i k)
    funext i j
    cases j using Fin.cases with
    | zero => exact (D i 0).trans (w i)
    | succ j =>
      change z (.inr i) j.succ = frob F i (p x j)
      induction i using Fin.induction with
      | zero => exact (D 0 j.succ).trans (b j)
      | succ i ih => exact (D i.succ j.succ).trans (f i j ih)
  · intro H i j
    apply sub_eq_zero.mpr
    refine (congrFun (congrFun H i) j).trans ?_
    symm
    cases j using Fin.cases with
    | zero => exact w i
    | succ j =>
      cases i using Fin.cases with
      | zero => exact b j
      | succ i => exact f i j (congrFun (congrFun H i.castSucc) _)
end MIPStar.GapFormal.HalfGap.Cable
end

/-! Single cells in the first data slot, before the Frobenius towers and pairs. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
variable [Fintype F] [Algebra (ZMod 2) F] (e : Frame F)

def group : Input F (Axis → F) (17*18) where
  bank := (Input.vec Axis (Input.bits e)).bank
  legal := (Input.vec Axis (Input.bits e)).legal
  single := (Input.vec Axis (Input.bits e)).single
  count := (Input.vec Axis (Input.bits e)).count.trans_eq (by rw [Wiring.axes])

def quad : Input F (Sym2 Axis → F) 153 where
  bank := (Input.free _).bank
  legal := (Input.free _).legal
  single := (Input.free _).single
  count := (Input.free _).count.trans_eq Wiring.pairs

def word : Input F (First.Addr F) 477 :=
  (Input.bits e).prod ((group e).prod quad)

def geo : Input F (Geo F) 1333 :=
  ((word e).prod (word e)).prod ((Input.fields Width.weight).prod
    ((Input.free (Fin 153)).prod (Input.free (Fin 69))))

def flags : Input F (F × F) 36 := (Input.bits e).prod (Input.bits e)

def selection : Input F (Feed.Flags F) 378 :=
  ((Input.free (Fin 153)).prod (Input.free (Fin 153))).prod ((flags e).prod (flags e))

def vault : Input F (Feed.Vault F) 1785 :=
  ((flags e).prod (flags e)).prod
    ((selection e).prod ((geo e).prod (Input.fields (Width.unit.pair Width.unit))))

abbrev Data (F : Type) := Feed.Vault F × Answer F

def data : Input F (Data F) 2245 := (vault e).prod (Input.free (Fin 460))

omit [Fintype F] in
lemma word_full : (word e).Full :=
  (Input.full_bits e).prod
    ((Input.Full.vec (I:=Axis) (Input.full_bits e)).prod (Input.full_free (Sym2 Axis)))

lemma geo_full : (geo e).Full :=
  ((word_full e).prod (word_full e)).prod ((Input.full_fields Width.weight).prod
    ((Input.full_free _).prod (Input.full_free _)))

omit [Fintype F] in
lemma flags_full : (flags e).Full := (Input.full_bits e).prod (Input.full_bits e)

omit [Fintype F] in
lemma sel_full : (selection e).Full :=
  ((Input.full_free _).prod (Input.full_free _)).prod ((flags_full e).prod (flags_full e))

lemma vault_full : (vault e).Full :=
  ((flags_full e).prod (flags_full e)).prod
    ((sel_full e).prod ((geo_full e).prod (Input.full_fields _)))

lemma data_full : (data e).Full := (vault_full e).prod (Input.full_free _)
end MIPStar.GapFormal.HalfGap.Cable
end

/-! Place three coefficient towers with their common multiplier. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) {z : X → V F} {p : X → First.Addr F}

omit [Fintype F] [CharP F 2] in
omit [Algebra (ZMod 2) F] in
/-- Compute either bit extractor from a stored input (sec:intermediate). -/
lemma split {f : X → F} (k : Stored a f) (i : Fin 2) :
    Seen a (fun x => splitBit r i (f x)) := by
  have l : Seen a (fun x => Root.low (f x)) := k.sq.add k.seen
  unfold splitBit
  by_cases h : i = 0
  · simp only [if_pos h]
    exact k.seen.add (l.scale r.val)
  simpa only [if_neg h] using l

omit [Fintype F] in
/-- Read a lifted coordinate as a linear combination of extracted bits (sec:intermediate). -/
lemma coord (v : ∀ i, Stored a (fun x => z x i)) (t : Fin 18) (i : Axis) :
    Seen a (fun x => liftCoord r e (z x) t i) :=
  Seen.sum (u:=fun j x => frob F t (e j) * input r (z x) i j)
    (fun j => (split r (v _) (First.part j).2).scale _)

/-- Three coefficients above each of the seventeen cycle axes at every exponent. -/
def columns (p : X → First.Addr F) (z : X → V F) (k : Axis × Fin 3) :=
  stripe (fun x j => (p x).2.2 (entry k.1 k.2 j))
    (fun x i => liftCoord r e (z x) i k.1)

def towers (p : X → First.Addr F) (z : X → V F) := family (columns r e p z)

omit [Fintype F] in
lemma build_towers (v : ∀ i, Stored a (fun x => z x i)) (k : (word e).Has a p) :
    Pins a (towers r e p z) := by
  have l : View a p := (word_full e).get k
  exact Pins.all _ fun j => pinned _ _ (fun _ => (l.snd.snd.atIndex _).seen)
    (fun t => coord r e v t j.1)

omit [Fintype F] in
lemma size (p : X → First.Addr F) (z : X → V F) :
    (towers r e p z).count = 918 := by
  rw [towers,count_family]
  change (∑ _ : Axis × Fin 3, Fintype.card (Fin 18)) = 918
  rw [sum_const,card_univ,Fintype.card_prod,Wiring.axes,
    Fintype.card_fin,Fintype.card_fin,smul_eq_mul]

omit [Fintype F] in
/-- Read the inner products without duplicating the inputs to 153 gates. -/
lemma inner (h : towers r e p z ≤ a) (t : Fin 18) (j : Sym2 Axis) :
    Seen a (fun x => (liftAddr (p x) t).2.2 j * liftCoord r e (z x) t (right j)) := by
  obtain ⟨⟨i,k⟩,rfl⟩ := orient.surjective j
  obtain ⟨⟨l,b⟩,rfl⟩ := trio.surjective k
  change Seen a (fun x => _ * liftCoord r e (z x) t (right (entry i l b)))
  simp only [at_col]
  have m := (included (columns r e p z) (i,l)).trans h
  exact (Seen.pair (columns r e p z (i,l)) t b.succ 0).mono m

end MIPStar.GapFormal.HalfGap.Cable
end
