import Connes.HalfGap.Base
import Connes.HalfGap.Game.Arrange
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.Charge
import Connes.HalfGap.Game.ChipPattern
import Connes.HalfGap.Game.ChipProducts
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Corner
import Connes.HalfGap.Game.CurveMinors
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Game.LoomLayout
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.PanelBound
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.SlotBits
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.RampEndpoint

/-! Orient each comparison and charge the actual role of the local word. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Loom
open Finset Chip ScalePrice
open ScalePrice.Feed (Width)
open ScalePrice.First.Slot (Side)
open MIPStar.GapFormal.HalfGap.Feed (Query Board Reply Receipt J Front Raw Book plan)
open ScalePrice.Tableau (Role)
open MIPStar.GapFormal.HalfGap.Tableau (AKey BKey Alice Bob across)
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (w : Front F)

abbrev allQuads := onWord quads quads

def format (i : Bit) (j : Alice) :=
  if i = 0 then trim w true j.1 else trim w false (across j).1

def Active (i : Bit) (j : Alice) (a : Bank F X) (u : X → Raw F) : Prop :=
  if i = 0 then Ready w true j.1 a u else Ready w false (across j).1 a u

theorem every (s : w.d = Cable.booth w.e) (i : Bit) (j : Alice) :
    ∃ l : Parcel F (Raw F) (allCells i j * 16934) (allPairs i j * 16934)
      (allQuads i j * 16934),
      ∀ {X : Type} {a : Bank F X} {u : X → Raw F}, l.Has a u →
        Active w i j a (fun x => format w i j (u x)) := by
  by_cases h : i = 0
  · rw [show allCells i j = cells j.1 from if_pos h,show allPairs i j = pairs j.1 from if_pos h,
      show allQuads i j = quads j.1 from if_pos h]
    obtain ⟨l,t⟩ := per_role w true s j.1
    refine ⟨l,?_⟩
    intro X a u k
    simp only [Active,format,if_pos h]
    exact t k
  rw [show allCells i j = cells (across j).1 from if_neg h,
    show allPairs i j = pairs (across j).1 from if_neg h,
    show allQuads i j = quads (across j).1 from if_neg h]
  obtain ⟨l,t⟩ := per_role w false s (across j).1
  refine ⟨l,?_⟩
  intro X a u k
  simp only [Active,format,if_neg h]
  exact t k

lemma alt (i k : Bit) (h : i ≠ k) (t : i ≠ 0) : k = 0 := by
  revert i k
  decide

def flag (i k : Bit) (j l : Alice) (u v : Raw F) :=
  if i ≠ k then (if i = 0 then test w j.1 (across l).1 u v
    else test w l.1 (across j).1 v u) else false

lemma flag_iff (i k : Bit) (j l : Alice) (u v : Raw F) :
    flag w i k j l u v = false ↔ (orient w.square i k).V j l u v = true := by
  unfold flag orient
  split_ifs
  · simp only [← Bool.not_eq_true']; rfl
  · simp only [← Bool.not_eq_true']; rfl
  · exact iff_of_true rfl rfl

lemma preserves (i k : Bit) (j l : Alice) (u v : Raw F)
    (h : flag w i k j l u v = false) :
    flag w i k j l (format w i j u) (format w k l v) = false := by
  unfold flag format at *
  by_cases q : i ≠ k
  · by_cases e : i = 0
    · have m : k ≠ 0 := by rwa [← e,ne_comm]
      simp only [if_pos q,if_pos e,if_neg m] at *
      exact trim_ok w _ _ u v h
    simp only [if_pos q,if_neg e,if_pos (alt i k q e)] at *
    exact trim_ok w _ _ v u h
  exact if_neg q

lemma compare_site (i k : Bit) (j l : Alice) {u : X → Raw F} {v : Y → Raw F}
    (h : Active w i j a u) (g : Active w k l b v) :
    Match a b (fun x y => flag w i k j l (u x) (v y)) := by
  unfold flag Active at *
  by_cases q : i ≠ k
  · by_cases e : i = 0
    · have m : k ≠ 0 := by rwa [← e,ne_comm]
      simp only [if_pos q,if_pos e,if_neg m] at *
      exact paired w _ _ h g
    simp only [if_pos q,if_neg e,if_pos (alt i k q e)] at *
    exact (paired w _ _ g h).flip
  simp only [if_neg q]
  exact trivial_match
end MIPStar.GapFormal.HalfGap.Loom
end

/-! Local cell, pair and four-cell budgets, including the overflow convention. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Loom
open Finset Chip ScalePrice
open ScalePrice.Feed (Width)
open ScalePrice.First.Slot (Side)
open MIPStar.GapFormal.HalfGap.Feed (Query Board Reply Receipt J Front Raw Book plan)
open ScalePrice.Tableau (Role)
open MIPStar.GapFormal.HalfGap.Tableau (AKey BKey Alice Bob across)
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}
open Power (Projection)
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (w : Front F)
variable [Field K] [Fintype K] (d : Projection K K Alice) (t : Layout K) (v z : Vertex K)

abbrev N := 16966324826223844

abbrev P := 6826594914434973

abbrev Q := 3310229162762600

def total (f : Bit → Alice → ℕ) :=
  ∑ j : Area K, f (role t v.1 j) (Power.word d v.2 j) * 16934

lemma rescale (f : Bit → Alice → ℕ) : total d t v f = 16934 * load d t f v := by
  rw [total,← sum_mul,mul_comm]
  rfl

lemma per_quad (k : Role L) : 11129 * quads k ≤ 1836 * pairs k := by
  cases k <;> simp [quads,pairs]

lemma quad_count (k : Bit) (j : Alice) :
    11129 * allQuads k j ≤ 1836 * allPairs k j := by
  simp only [allQuads,allPairs,onWord]
  split <;> exact per_quad _

lemma quad_fit (h : withinBudget d t v) : total d t v allQuads ≤ Q := by
  have u : total d t v allPairs ≤ P := (rescale d t v _).trans_le h.2
  have l : 11129 * total d t v allQuads ≤ 1836 * total d t v allPairs := by
    unfold total
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (quad_count _ _)
  unfold P at u
  unfold Q
  omega

def adjust (u : Book F K) : Book F K := fun j =>
  format w (role t v.1 j) (Power.word d v.2 j) (u j)

structure Store where
  input : Parcel F (Book F K) N P Q
  access : withinBudget d t v → ∀ j,
    Active w (role t v.1 j) (Power.word d v.2 j) input.bank
      (fun u => adjust w d t v u j)

lemma load_book (s : w.d = Cable.booth w.e) : Nonempty (Store w d t v) := by
  by_cases h : withinBudget d t v
  · have e (j : Area K) := every w s (role t v.1 j) (Power.word d v.2 j)
    choose l g using e
    let f := Parcel.array l
    have n : total d t v allCells ≤ N := (rescale d t v _).trans_le h.1
    have p : total d t v allPairs ≤ P := (rescale d t v _).trans_le h.2
    refine ⟨⟨⟨f.bank,f.legal,f.room.more n p (quad_fit d t v h)⟩,fun _ j => ?_⟩⟩
    exact g j (Parcel.array_at l f.has j)
  let p : Book F K → Empty → F := fun _ _ => 0
  have j : Function.Surjective p := fun _ => ⟨0,funext fun u => u.elim⟩
  exact ⟨⟨(Input.free Empty).parcel.project p j (by simp) (Nat.zero_le _) (Nat.zero_le _),
    fun k => (h k).elim⟩⟩
end MIPStar.GapFormal.HalfGap.Loom
end

/-! One equality describes all selected comparisons after prefix normalization. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Loom
open Finset Chip ScalePrice
open ScalePrice.Feed (Width)
open ScalePrice.First.Slot (Side)
open MIPStar.GapFormal.HalfGap.Feed (Query Board Reply Receipt J Front Raw Book plan)
open ScalePrice.Tableau (Role)
open MIPStar.GapFormal.HalfGap.Tableau (AKey BKey Alice Bob across)
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}
open Power (Projection)
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (w : Front F)
variable [Field K] [Fintype K] (d : Projection K K Alice) (t : Layout K) (v z : Vertex K)

abbrev Stripe (K : Type) := Area K × Lane

def atSite (j : Area K) (u y : Book F K) :=
  flag w (role t v.1 j) (role t z.1 j) (Power.word d v.2 j) (Power.word d z.2 j)
    (u j) (y j)
variable [DecidableEq K]

omit [DecidableEq K] in
lemma all_iff (u y : Book F K) :
    matchesAll d t w.square v z u y = true ↔ ∀ j, atSite w d t v z j u y = false := by
  simp only [matchesAll,decide_eq_true_eq,atSite,flag_iff,pattern,views]

lemma keep (u y : Book F K) (h : matchesAll d t w.square v z u y = true) :
    matchesAll d t w.square v z (adjust w d t v u) (adjust w d t z y) = true := by
  rw [all_iff] at h ⊢
  intro j
  exact preserves w _ _ _ _ _ _ (h j)
variable (l : Store w d t v) (r : Store w d t z)

lemma summary (h : withinBudget d t v) (k : withinBudget d t z) :
    ∃ p q : Book F K → Stripe K → F, View l.input.bank p ∧ View r.input.bank q ∧
      ∀ u y, matchesAll d t w.square v z (adjust w d t v u) (adjust w d t z y) = true ↔
        p u = q y := by
  have e (j : Area K) := compare_site w _ _ _ _ (l.access h j) (r.access k j)
  unfold Match at e
  choose f g m n c using e
  refine ⟨fun u x => f x.1 u x.2,fun y x => g x.1 y x.2,
    View.array fun x => (m x.1).atIndex x.2,View.array fun x => (n x.1).atIndex x.2,?_⟩
  intro u y
  rw [all_iff]
  exact ⟨fun e => funext fun x => congrFun ((c x.1 u y).mp (e x.1)) x.2,
    fun e i => (c i u y).mpr (funext fun j => congrFun e (i,j))⟩

end MIPStar.GapFormal.HalfGap.Loom
end

/-! The honest word measurements are shared on the two sides. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Finset Signal Power Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Codes SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]

def Twin {X R : Type} (V : X → X → R → R → Bool) :=
  ∃ (Z A : Type) (_ : Fintype A) (S : Synchronous Z A) (q : X → Z) (l : X → A → R),
    ∀ x y u v, S.corr (q x) (q y) u v ≠ 0 → V x y (l x u) (l y v) = true
variable {X A : Type} [Fintype X] [Nonempty X] {G : Game X X A A}
    [Fintype F] (d : Projection F F X) (a : Layout F)

lemma view_reverse (i j : Bit) (x y : X) (u v : A) :
    (orient G i j).V x y u v = (orient G j i).V y x v u := by
  have bit (z : Bit) : z = 0 ∨ z = 1 := (by decide : ∀ w : Bit, w = 0 ∨ w = 1) z
  rcases bit i with rfl|rfl <;> rcases bit j with rfl|rfl <;>
    simp [orient,other,skipGame,freeGame]

lemma mirror_words (v w : Vertex F) (x y : Area F → A) :
    matchesAll d a G v w x y = true → matchesAll d a G w v y x = true := by
  simp only [matchesAll,decide_eq_true_eq,pattern,views]
  intro h i
  rw [view_reverse]
  exact h i

theorem twins (h : Mirrors G.V) : Twin (matchesAll d a G) := by
  obtain ⟨Z,E,_,S,l,m,f,g,w⟩ := h
  let sc := Fintype.equivFin (Area F)
  let ask := fun v : Vertex F => fun i =>
    if role a v.1 (sc.symm i) = 0 then l (word d v.2 (sc.symm i)) else
      m (word d v.2 (sc.symm i))
  let read := fun (v : Vertex F) (u : Fin (Fintype.card (Area F)) → E) (i : Area F) =>
    (if role a v.1 i = 0 then f (word d v.2 i) else g (word d v.2 i)) (u (sc i))
  refine ⟨_,_,_,S.pow _,ask,read,?_⟩
  intro x y u v hu
  simp only [matchesAll,decide_eq_true_eq,pattern,views,read]
  intro i
  refine selected_win S l m f g w _ _ _ _ _ _ ?_
  simpa only [ask,Equiv.symm_apply_apply] using S.proj hu (sc i)
end MIPStar.GapFormal.HalfGap
end

/-! Build the actual colored comparison
from the first game, trimming only at readout. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap
open Finset Signal Power Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Codes SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Feed (Front Book)
open Tableau (Alice)
open Loom Chip
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {E : Fin 14 ↪ F} {s : Fin 17 ↪ F} (D : Sites E s)
    (w : Front F) (d : Projection K K Alice) (t : Layout K)
    (x y : Vertex K)

lemma prepared (q : Fintype.card F = 2^18) (l : Store w d t x) (m : Store w d t y) :
    let r := (equip D l.input).val
    let j := (equip D m.input).val
    Nonempty (Dual r j (fun u v => matchesAll d t w.square x y u v = true)
      (fun u v => withinBudget d t x → withinBudget d t y →
        matchesAll d t w.square x y (adjust w d t x u) (adjust w d t y v) = true)) := by
  dsimp only
  suffices h : Nonempty (Matchup (equip D l.input).val (equip D m.input).val
      (fun u v => matchesAll d t w.square x y u v = true)
      (fun u v => withinBudget d t x → withinBudget d t y →
        matchesAll d t w.square x y (adjust w d t x u) (adjust w d t y v) = true)) from
    draw q (Classical.choice h)
  by_cases a : withinBudget d t x
  · by_cases b : withinBudget d t y
    · obtain ⟨f,g,p,r,h⟩ := summary w d t x y l m a b
      have p' : View (equip D l.input).val.a f := (equip D l.input).property.symm ▸ p
      have r' : View (equip D m.input).val.a g := (equip D m.input).property.symm ▸ r
      exact Matchup.make p' r' (fun u v e => (h u v).mp (Loom.keep w d t x y u v e))
        (fun u v e _ _ => (h u v).mpr e)
    · exact ⟨Matchup.blank (fun _ _ _ k => (b k).elim)⟩
  · exact ⟨Matchup.blank (fun _ _ k => (a k).elim)⟩

include d t in
theorem connected (q : Fintype.card F = 2^18) (b : Fintype.card K = 128)
    (r : w.d = Cable.booth w.e) (h : w.Good) :
    ∃ L : Link D (Quad K) (Book F K), Rare L.gate ∧ Screen L.V ∧ Twin L.V := by
  let u := fun x => Classical.choice (load_book w d t x r)
  let a := fun x => (equip D (u x).input).val
  obtain ⟨L,g,k⟩ := Link.orient a (withinBudget d t) (matchesAll d t w.square)
    (mirror_words d t) (adjust w d t) (fun x y => prepared D w d t x y q (u x) (u y))
  refine ⟨L,?_⟩
  rw [g,k]
  exact ⟨rare d t b,screen d t b w.free w.comparison w.total (w.finite h),
    twins d t w.honest⟩

end MIPStar.GapFormal.HalfGap
end

/-! Selector evaluation and the degree-thirteen root test on an arbitrary label. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Polynomial
open ScalePrice.Wire (poly poly_degree coeff_at rebuild array)
variable (E : Fin 14 ↪ F)

lemma read_poly {f : F → F} {p : F[X]} (h : p.natDegree ≤ 13) (e : ∀ t, p.eval t = f t) :
    readout E f = array (n:=4) p := by
  have w : p.degree < ↑(#(univ : Finset (Fin 14))) := by
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < 14 by omega))
  funext i
  have a := congrArg (fun q : F[X] => q.coeff i.val)
    (Lagrange.eq_interpolate E.injective.injOn w)
  simpa only [Lagrange.interpolate_apply,finset_sum_coeff,coeff_C_mul,e,readout,dual,array]
    using a.symm
variable [Fintype F] (s : Fin 17 ↪ F) (l : Outcome F) (z : Path F)

def low := selectAt E s (decoded l).val z

theorem correct_low (h : Honest s l) (t : F) :
    evalAt (n:=4) t (low E s l z) = reading s l (pointAt z t) := by
  obtain ⟨p,hp,u⟩ := h.2.2 z
  have b := read_poly E (hp.trans (by decide : 4 ≤ 13)) u
  rw [low,selectAt,b,evalAt,rebuild _ hp]
  exact u t

theorem selected :
    Degree 13 (fun t => reading s l (pointAt z t)) := by
  have w (t : F) : Function.update (pointAt z 0) 0 t = pointAt z t := by
    funext i
    induction i using Fin.cases <;> simp [pointAt]
  simpa only [w] using bound s l 0 (pointAt z 0)

/-- Nonmatching coefficients force a nonzero difference polynomial even for
selector restrictions of degree greater than four. -/
theorem wrong [DecidableEq F] (v : Selector F) (h : low E s l z ≠ v) :
    #{t : F | reading s l (pointAt z t) = evalAt (n:=4) t v} ≤ 13 := by
  obtain ⟨p,hp,u⟩ := selected s l z
  have a : p ≠ poly (n:=4) v := by
    intro e
    apply h
    change readout E (fun t => reading s l (pointAt z t)) = v
    rw [read_poly E hp u,e]
    exact funext (coeff_at v)
  have r := ScalePrice.Wire.root_set (sub_ne_zero.mpr a)
    ((natDegree_sub_le _ _).trans (max_le hp ((poly_degree _).trans (by decide))))
  simpa only [eval_sub,sub_eq_zero,evalAt,u] using r

theorem detect [DecidableEq F] (q : Fintype.card F = 2^18)
    (v : Selector F) (h : low E s l z ≠ v) :
    (Signal.Draw.uniform F).E (fun t =>
      if reading s l (pointAt z t) = evalAt (n:=4) t v then 1 else 0) ≤ 13/262144 := by
  have k := wrong E s l z v h
  simp only [Signal.Draw.E,Signal.Draw.uniform,← mul_sum,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one,q]
  rw [div_eq_inv_mul,show (↑(2^18:ℕ) : ℝ) = 262144 by norm_num]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast k) (by positivity)
end MIPStar.GapFormal.HalfGap.Codes
end

/-! Realize the ledger using the selected rows, weights and legal line answers. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.SumTest
open Wire Finset
open ScalePrice.SumTest (Degree)
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Codes Signal
open ScalePrice (FiniteOdds)

/-- The batch experiment and independent coding choices. -/
structure Kit (F : Type) [Field F] [Fintype F] where
  batches : Draw (Batch F)
  simple : FiniteOdds batches
  atSlot : Batch F → Fin 12 → Point F
  compress : Batch F → Fin 12 → F → Seven
  π : F → Boundary.Tag
  good : Boundary.Good π
  hash : Index → Wire.Report F → Wire.Hash
  collision : HS.Collision (Draw.uniform Index) hash 0.0043983

namespace Link
variable {W R : Type} [Fintype F] [DecidableEq F]
    {E : Fin 14 ↪ F} {s : Fin 17 ↪ F} {D : Sites E s} (L : Link D W R)

def part (i : Wire.Pair (Addr W)) := Classical.choose (L.represent i)

def func (i : Wire.Pair (Addr W)) (l : Outcome F) :=
  applyAt E s (decoded l).val (L.part i)

lemma spec (i : Wire.Pair (Addr W)) (l : Outcome F) :
    Individual 39 (L.func i l) ∧ ∑ j, L.func i l (grid E j) = L.cost i (Codes.get s D l) :=
  Classical.choose_spec (L.represent i) _ (decoded l).property

def steps (i : Wire.Pair (Addr W)) (j : Fin 16) (u : Past F j) (l : Outcome F) :=
  Classical.choose (reportable E j (L.func i l) u (L.spec i l).1)

def chain (i : Wire.Pair (Addr W)) (z : Path F) (j : Fin 17) (l : Outcome F) :=
  claims E (L.func i l) z j

def checksum (E : Fin 14 ↪ F) (a : Wire.Report F) := ∑ j, evalAt (n:=39) (E j) a

theorem previous_sum (i : Wire.Pair (Addr W)) (z : Path F) (j : Fin 16) (l : Outcome F) :
    L.chain i z j.castSucc l = checksum E (L.steps i j (past j z) l) := by
  rw [chain,prior,checksum]
  exact sum_congr rfl fun t _ =>
    (Classical.choose_spec (reportable E j (L.func i l) (past j z) (L.spec i l).1) (E t)).symm

theorem next_sum (i : Wire.Pair (Addr W)) (z : Path F) (j : Fin 16) (l : Outcome F) :
    L.chain i z j.succ l = evalAt (n:=39) (z j) (L.steps i j (past j z) l) := by
  rw [chain,current]
  exact (Classical.choose_spec (reportable E j (L.func i l) (past j z) (L.spec i l).1) (z j)).symm
variable (b : Kit F)

def plan : Protocol (Addr W) F where
  lines := Curve.through (chart s)
  batches := b.batches
  atSlot := b.atSlot
  scalar := scalar s
  compress := b.compress
  last := L.part
  total := checksum E
  π := b.π
  hash := b.hash

def ledger (q : Fintype.card F = 2^18) : (L.plan b).Ledger (Outcome F) where
  ok := Codes.ok
  clean := Honest s
  reading := reading s
  word := answer
  honest := accurate s
  start i l := L.cost i (Codes.get s D l)
  sums := L.chain
  reports := L.steps
  letters := low E s
  first i z := funext fun l => (initial E _ z).trans (L.spec i l).2
  last i z l := terminal E _ z
  before := L.previous_sum
  after := L.next_sum
  evaluate l h z := correct_low E s l z h
  detect l z v h := by
    refine le_trans ?_ (Codes.detect E s l z q v h)
    apply Draw.mono
    intro t
    split_ifs <;> exact le_rfl

theorem mirrors (q : Fintype.card F = 2^18) (h : s 0 = 0) (a : Twin L.V) :
    Mirrors (L.plan b).verify := by
  obtain ⟨Z,A,_,S,u,v,k⟩ := a
  choose l c n using realizes s D h
  refine (L.ledger b q).perfect S u (fun i j => l (L.put i (v i j))) ⟨fun _ _ => c _,?_⟩
  intro i j x y g r
  change L.cost (i,j,r) (Codes.get s D _) = L.cost (j,i,r) (Codes.get s D _)
  rw [n,n]
  exact L.mirror i j _ _ (k i j x y g) r

end Link
end MIPStar.GapFormal.HalfGap.SumTest
end
