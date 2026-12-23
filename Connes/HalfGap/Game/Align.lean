import Connes.HalfGap.Base
import Connes.HalfGap.Game.Translation
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching

/-! Separate the agreeing and disagreeing reference projections. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.North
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
variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (M : Projectors A ι) (N : Projectors B ι) (v : ι → ℂ) [DecidableEq B]
    (f : A → B → Bool)

def partRisk (b : B) := ∑ a, if f a b then N₂ (M.E a *ᵥ v) else 0

omit [Fintype B] [DecidableEq B] in
lemma part_nn (b : B) : 0 ≤ partRisk M v f b :=
  sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl

omit [Fintype B] [DecidableEq B] in
lemma part_le (b : B) : partRisk M v f b ≤ N₂ v := by
  refine le_trans ?_ (ScalePrice.Travel.total M v).le
  exact sum_le_sum fun a _ => by split; exact le_rfl; exact sq_nonnegative _

lemma perp (b : B) : N₂ (N.E b *ᵥ v - v) = ScalePrice.Travel.other N v b := by
  have h := complementary v N b
  rw [sq_sub,ip_sym,← sq_proj]
  linarith only [h]

lemma local_ref (b : B) :
    risk M N v f ≤ ScalePrice.Travel.other N v b + (√(ScalePrice.Travel.other N v b)+√(partRisk M v f b))^2 := by
  change (∑ t, partRisk M (N.E t *ᵥ v) f t) ≤ _
  rw [separate _ b]
  apply add_le_add
  · refine sum_le_sum fun t _ => ?_
    split
    · exact le_rfl
    · exact part_le ..
  · have a := mask M (N.E b *ᵥ v) v (fun a => f a b)
    rw [perp] at a
    exact a
variable {M N}

theorem ref_shift {R : Projectors B ι} (h : Apart N R) (g : Apart M R) :
    risk M N v f ≤ risk N R v mismatch +
      (√(risk N R v mismatch)+√(risk M R v f))^2 := by
  rw [← risk_sum v g h f,dispute]
  refine (sum_le_sum (s:=univ) (fun b _ => local_ref M N (R.E b *ᵥ v) f b)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  have a := Signal.sum_triangle
    (fun b => other_nn N (R.E b *ᵥ v) b) (fun b => part_nn M (R.E b *ᵥ v) f b)
    (fun b => le_refl ((√(ScalePrice.Travel.other N (R.E b *ᵥ v) b)+√(partRisk M (R.E b *ᵥ v) f b))^2))
  exact (sqrt_le_iff.mp a).2

end MIPStar.GapFormal.HalfGap.North
end

/-! Three reference comparisons with their common joint cost. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.North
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
open BridgeJoin (sq_nonnegative)
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] {J M : Projectors (Q × V) ι} {X : Projectors V ι} (v : ι → ℂ)
    (z : Q × V)
variable (R : Fin 3 → Projectors (Q × V) ι)

lemma reference_bound (i : Fin 3) (h : Apart J (R i)) (g : Apart X (R i)) :
    risk X (group J (K.test i)) v (K.bad i) ≤
    risk J (R i) v (checkJ K i) +
    (√(risk J (R i) v (checkJ K i)) + √(risk X (R i) v (checkX K i)))^2 := by
  refine (ref_shift v (K.bad i) (h.coarsen (K.test i) (K.ref i))
    (g.coarseR (K.ref i))).trans ?_
  rw [readout _ h,risk_right _ g]
  refine add_le_add le_rfl (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (sqrt_le_sqrt (risk_mono _ _ _ ?_))) _)
  intro u b hb
  simp only [checkX,mismatch,decide_eq_true_eq]
  intro he
  rw [K.agree i b u he] at hb
  contradiction

lemma joint_refs (h : ∀ i, Apart J (R i)) (g : ∀ i, Apart X (R i)) :
    (∑ i, risk X (group J (K.test i)) v (K.bad i)) ≤
    refsJ K v R J + (√(refsJ K v R J) + √(refsX K v R X))^2 := by
  refine (sum_le_sum (s:=univ) (fun i _ => reference_bound K v R i (h i) (g i))).trans ?_
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  exact (sqrt_le_iff.mp (Signal.sum_triangle
    (fun i => risk_nn v J (R i) (checkJ K i))
    (fun i => risk_nn v X (R i) (checkX K i))
    (fun i => le_refl ((√(risk J (R i) v (checkJ K i))+
      √(risk X (R i) v (checkX K i)))^2)))).2

end MIPStar.GapFormal.HalfGap.North
end

/-! Mirror and reference estimate for a single seed. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.North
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
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)

section

lemma joint_step {a b c s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b+a ≤ 2.92^2*s) (h' : c ≤ 2*t) :
    b+(√a+√c)^2 ≤ (√(2.92^2*s)+√(2*t))^2 := by
  have hs : 0 ≤ 2.92^2*s := (add_nonneg hb ha).trans h
  have ht := hc.trans h'
  have e := mul_le_mul (sqrt_le_sqrt (show a ≤ 2.92^2*s by linarith only [hb,h]))
    (sqrt_le_sqrt h') (sqrt_nonneg _) (sqrt_nonneg _)
  rw [add_sq,add_sq,sq_sqrt ha,sq_sqrt hc,sq_sqrt hs,sq_sqrt ht]
  linarith only [e,h,h']
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

theorem local_mirror :
    energy K J X v ≤ (√(2.92^2*ScalePrice.Travel.other J v z)+√(2*aux K J X v z))^2 := by
  have h := average (U V) (fun k u => X.E u *ᵥ ScalePrice.Travel.cost K J X v z.1 k) (piece K J X v z)
  simp only [ScalePrice.Travel.total] at h
  refine (energy_le K J X v z).trans ?_
  refine (add_le_add le_rfl (sqrt_le_iff.mp h).2).trans ?_
  exact joint_step (Draw.nn _ (fun _ => sum_nonneg fun _ _ => sq_nonnegative _))
    (mul_nonneg (by norm_num) (other_nn _ _ _))
    (Draw.nn _ (fun _ => sum_nonneg fun _ _ => sq_nonnegative _))
    (Mirror.three_blocks K J X v z) (enlarge K J X v z)
end
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] {J M : Projectors (Q × V) ι} {X : Projectors V ι} (v : ι → ℂ)
    (z : Q × V)
variable (R : Fin 3 → Projectors (Q × V) ι)

/-- Combined root jointPrice of mirror disagreement and both sets of reference comparisons
(eq:jointloss). -/
def jointPrice (K : Scheme Q V) (J : Projectors (Z) ι) (X : Projectors V ι)
    (M : Projectors (Z) ι) (R : Fin 3 → Projectors (Z) ι) (v : ι → ℂ) :=
  2.92*√(risk J M v mismatch) +
    √(2*(refsJ K v R J + (√(refsJ K v R J) + √(refsX K v R X))^2))

/-- eq:jointloss. Keep the reference term under a single radical. -/
theorem joint_bound (h : Apart J M) (g : Apart X M)
    (p : ∀ i, Apart J (R i)) (q : ∀ i, Apart X (R i)) :
    √(energy K J X v) ≤ jointPrice K J X M R v := by
  have w := Signal.sum_triangle
    (fun a => mul_nonneg (by norm_num : (0 : ℝ) ≤ 2.92^2) (other_nn J (M.E a *ᵥ v) a))
    (fun a => mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (aux_nn K J X (M.E a *ᵥ v) a))
    (fun a => local_mirror K J X (M.E a *ᵥ v) a)
  rw [energy_sum _ _ h g,← mul_sum,← mul_sum,← dispute,
    sqrt_mul (by norm_num : (0 : ℝ) ≤ 2.92^2),sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2.92)] at w
  have e := (aux_drop K v h g).trans (joint_refs K v R p q)
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at w
  exact w.trans (add_le_add le_rfl (sqrt_le_sqrt (mul_le_mul_of_nonneg_left e (by norm_num))))

end MIPStar.GapFormal.HalfGap.North
end

/-! The data error splits into wrong question and wrong answer at the right question. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.North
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
local notation "GapFormal.coarse" => BridgeHybrid.part
variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (D : Projectors B ι) (v : ι → ℂ)

def wrong (b : B) := ScalePrice.Travel.other (group J (item T)) (D.E b *ᵥ v) (index T b)

def fine (b : B) (k : V) := ∑ a, if mismatch (T.old a) (T.answer b) then
    N₂ (J.E a *ᵥ signedData T J D v b k) else 0

omit [Fintype I] in
lemma fine_le (b : B) (k : V) :
    wrong T J D v b + fine T J D v b k ≤ partialCost T J D v b := by
  rw [wrong,missed,fine,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases h : item T a = index T b
  · rw [if_pos h,zero_add]
    by_cases e : mismatch (T.old a) (T.answer b)
    · have m : ScalePrice.Travel.compare T a b := by
        simp only [ScalePrice.Travel.compare,mismatch,decide_eq_true_eq] at e ⊢
        exact fun g => e (congrArg Prod.snd g)
      rw [if_pos e,if_pos m]
      exact signed_contract T J D v b k a
    rw [if_neg e]
    split
    · exact sq_nonnegative _
    exact le_rfl
  have m : ScalePrice.Travel.compare T a b := by
    simp only [ScalePrice.Travel.compare,mismatch,decide_eq_true_eq]
    exact fun g => h (congrArg Prod.fst g)
  rw [if_neg h,if_pos m,signedData,signed,mulVec_mulVec _ _ (ScalePrice.Travel.diag _ _),
    mul_band,smul_mulVec,sq_scale]
  unfold item at h
  simp [coeff,h]

def pointCost (b : B) (k : V) :=
  ScalePrice.Travel.cost T.scheme (group J T.label) X (D.E b *ᵥ v) (index T b) k

omit [Fintype I] [DecidableEq I] in
lemma move_eq (b : B) (k : V) : N₂ (target T J X D v b k - pointCost T J X D v b k) =
    wrong T J D v b := by
  have q : branch (group J T.label) (index T b) = GapFormal.coarse J (item T) (index T b) :=
    congrArg (fun P : Projectors Q ι => P.E (index T b)) (ScalePrice.Travel.regroup J T.label Prod.fst)
  rw [target,pointCost,ScalePrice.Travel.cost,q,sub_sub_sub_cancel_right,← mulVec_sub,
    ScalePrice.Travel.walk,sq_unit (obs_unit _ _),
    sq_sub]
  have e := perp (group J (item T)) (D.E b *ᵥ v) (index T b)
  rw [sq_sub,ip_sym] at e
  rw [add_comm]
  exact e

end MIPStar.GapFormal.HalfGap.North
end

/-! Select only the data prompt's one question in the movement term. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.North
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
variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (D : Projectors B ι) (v : ι → ℂ)

lemma together {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ c) :
    √a+√b ≤ √(2*c) := by
  apply le_sqrt_of_sq_le
  linarith only [sq_sqrt ha,sq_sqrt hb,sq_nonneg (√a-√b),h]

omit [Fintype I] in
lemma penalty_bound (b : B) (k : V) :
    penalty T J X D v b k ≤
    (√(2*partialCost T J D v b)+√(N₂ (pointCost T J X D v b k)))^2 := by
  refine (mask J (ScalePrice.Travel.walk T.scheme X (index T b) k *ᵥ D.E b *ᵥ v)
    (signedData T J D v b k) (fun a => mismatch (T.old a) (T.answer b))).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  change √(N₂ (target T J X D v b k)) + √(fine T J D v b k) ≤ _
  have h := ScalePrice.Travel.split (target T J X D v b k) (pointCost T J X D v b k)
  rw [move_eq] at h
  have a := sqrt_le_iff.mpr (And.intro (by positivity) h)
  have e : 0 ≤ fine T J D v b k :=
    sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl
  have w : 0 ≤ wrong T J D v b := other_nn ..
  linarith only [a,together w e (fine_le T J D v b k)]
variable {J X D}

omit [Fintype I] [DecidableEq I] in
lemma selected_cost (h : Apart J D) (g : Apart X D) (k : V) :
    (∑ b, N₂ (pointCost T J X D v b k)) ≤
      ∑ q, N₂ (ScalePrice.Travel.cost T.scheme (group J T.label) X v q k) := by
  let L := group J T.label
  calc
    _ ≤ ∑ b, ∑ q, N₂ (ScalePrice.Travel.cost T.scheme L X (D.E b *ᵥ v) q k) :=
      sum_le_sum fun b _ => single_le_sum
        (f:=fun q => N₂ (ScalePrice.Travel.cost T.scheme L X (D.E b *ᵥ v) q k))
        (fun _ _ => sq_nonnegative _) (mem_univ (index T b))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      have j : Apart L D := h.coarseL T.label
      have hq (z : B) : Commute (branch L q) (D.E z) := j.coarseL Prod.fst q z
      have hs (z : B) : Commute (signed T.scheme L q k) (D.E z) := j.mult _ z
      have hw (z : B) : Commute (ScalePrice.Travel.walk T.scheme X q k) (D.E z) :=
        g.mult (fun u => sign T.scheme q u k) z
      simp only [ScalePrice.Travel.cost,commute_vec v (hq _),commute_vec v (hs _),
        commute_vec (branch L q *ᵥ v) (hw _),← mulVec_sub,ScalePrice.Travel.total]
      rfl

end MIPStar.GapFormal.HalfGap.North
end

/-! Equation northdata for the three-block scheme. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.North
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
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (D : Projectors B ι) (v : ι → ℂ)
variable (M : Projectors (Q × V) ι) (R : Fin 3 → Projectors (Q × V) ι)

def bill := √2*√(copy T J D v) + jointPrice T.scheme (group J T.label) X M R v
variable {J X D M R}

omit [Fintype I] in
theorem recover (h : Apart J D) (g : Apart X D) (hm : Apart J M) (gm : Apart X M)
    (hr : ∀ i, Apart J (R i)) (gr : ∀ i, Apart X (R i)) :
    √((U V).E (fun k => ∑ b, penalty T J X D v b k)) ≤ bill T J X D v M R := by
  have cap (k : V) : ∑ b, penalty T J X D v b k ≤
      (√(2*copy T J D v)+√(∑ b, N₂ (pointCost T J X D v b k)))^2 := by
      have a := Signal.sum_triangle
        (fun b => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (partial_nn T J D v b))
        (fun b => sq_nonnegative (pointCost T J X D v b k)) (fun b => penalty_bound T J X D v b k)
      rw [← mul_sum] at a
      exact (sqrt_le_iff.mp a).2
  have e := (U V).triangle
    (fun _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (risk_nn v J D (ScalePrice.Travel.compare T)))
    (fun k => sum_nonneg (s:=univ) fun b _ => sq_nonnegative (pointCost T J X D v b k))
    cap
  rw [Draw.const,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at e
  have b := joint_bound T.scheme v R (hm.coarseL T.label) gm
    (fun i => (hr i).coarseL T.label) gr
  exact e.trans (add_le_add le_rfl
    ((sqrt_le_sqrt ((U V).mono (selected_cost T v h g))).trans b))

end MIPStar.GapFormal.HalfGap.North
end

/-! Sets and their translates in the additive group of six bits. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

abbrev Slot := Fin 6 → ZMod 2

abbrev Family := Finset Slot

abbrev Diag := Fin 20

abbrev Index := Fin 52888064

lemma card_slot : Fintype.card Slot = 64 := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  norm_num

lemma twice (a x : Slot) : a+(a+x) = x := by
  have t : ∀ i j : ZMod 2, i + (i+j) = j := by decide
  exact funext fun i => t _ _

def shift (a : Slot) (s : Family) := s.image (a+·)

lemma shifted (a : Slot) (s : Family) : (shift a s).card = s.card :=
  card_image_of_injective _ (add_right_injective a)

lemma mem_shift {a x : Slot} {s : Family} : x ∈ shift a s ↔ a+x ∈ s := by
  constructor
  · intro h
    obtain ⟨y,h,rfl⟩ := mem_image.mp h
    rwa [twice]
  · exact fun h => mem_image.mpr ⟨_,h,twice _ _⟩

lemma trans (a b : Slot) (s t : Family) :
    (shift a s ∩ shift b t).card = (shift (a+b) s ∩ t).card := by
  rw [← shifted b (shift a s ∩ shift b t)]
  congr 1
  ext i
  simp [mem_shift,twice,add_assoc]

def pool : Finset Family := powersetCard 20 univ

lemma mem_pool (s : Family) : s ∈ pool ↔ s.card = 20 := by simp [pool]

lemma count : pool.card = Nat.choose 64 20 := by
  rw [pool,card_powersetCard,card_univ,card_slot]

def includeAll (s : Family) := pool.filter fun t => s ⊆ t

lemma contains (s : Family) :
    (includeAll s).card ≤ (64-s.card).choose (20-s.card) := by
  have h : (includeAll s).card ≤ (powersetCard (20-s.card) sᶜ).card := by
    apply card_le_card_of_injOn (fun t => t \ s)
    · intro t ht
      change t ∈ includeAll s at ht
      change t \ s ∈ powersetCard (20-s.card) sᶜ
      obtain ⟨u,v⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,
        by rw [card_sdiff_of_subset v,(mem_pool _).mp u]⟩
    · intro t ht u hu e
      change t ∈ includeAll s at ht
      change u ∈ includeAll s at hu
      dsimp only at e
      rw [← sdiff_union_of_subset (mem_filter.mp ht).2,e,
        sdiff_union_of_subset (mem_filter.mp hu).2]
  rwa [card_powersetCard,card_compl,card_slot] at h

def block (a : Slot) (u : Family) := u ∪ shift a u

lemma closed (a x : Slot) (u : Family) :
    a+x ∈ block a u ↔ x ∈ block a u := by
  simp only [block,mem_union,mem_shift,twice]; exact or_comm

lemma two_new (a x : Slot) (u : Family) (ha : a ≠ 0) (hx : x ∉ block a u) :
    (block a (insert x u)).card = (block a u).card+2 := by
  have n : a+x ∉ block a u := mt (closed _ _ _).mp hx
  have h : block a (insert x u) = insert x (insert (a+x) (block a u)) := by
    simp only [block,shift,image_insert,insert_union,union_insert]; exact Finset.insert_comm ..
  rw [h,card_insert_of_notMem _,card_insert_of_notMem n]
  · simp only [mem_insert,not_or]
    exact ⟨fun e => ha (add_right_cancel (e.symm.trans (zero_add x).symm)),hx⟩

/-- A translate sharing more than 16 positions already supplies nine complete pairs. -/
lemma extract {a : Slot} (ha : a ≠ 0) {s : Family} (k : 16 < (shift a s ∩ s).card)
    (n : ℕ) (hn : n ≤ 9) :
    ∃ u : Family, u.card = n ∧ (block a u).card = 2*n ∧ block a u ⊆ s := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp [block,shift],by simp [block,shift]⟩
  | succ n ih =>
    obtain ⟨u,hu,hb,t⟩ := ih (by omega)
    obtain ⟨x,hx,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show (block a u).card < (shift a s ∩ s).card by omega)
    refine ⟨insert x u,?_,?_,?_⟩
    · rw [card_insert_of_notMem (fun e => ne (mem_union_left _ e)),hu]
    · rw [two_new a x u ha ne,hb]
      omega
    · obtain ⟨h,g⟩ := mem_inter.mp hx
      have v := mem_shift.mp h
      simp only [block,shift,image_insert,insert_union,union_insert]
      exact insert_subset v (insert_subset g t)

def loop (a : Slot) := pool.filter fun s => 16 < (shift a s ∩ s).card

theorem loop_le {a : Slot} (ha : a ≠ 0) :
    (loop a).card ≤ Nat.choose 64 9 * Nat.choose 46 2 := by
  let b := (powersetCard 9 (univ : Family)).filter fun u => (block a u).card = 18
  have h : loop a ⊆ b.biUnion fun u => includeAll (block a u) := by
    intro s hs
    rw [loop,mem_filter] at hs
    have ex := extract (s:=s) ha hs.2 9 le_rfl
    let u := ex.choose
    have h₀ := ex.choose_spec
    rw [mem_biUnion]
    refine ⟨u,?_,?_⟩
    · dsimp only [b]
      rw [mem_filter,mem_powersetCard]
      exact ⟨⟨subset_univ _,h₀.1⟩,h₀.2.1⟩
    · rw [includeAll,mem_filter]
      exact ⟨hs.1,h₀.2.2⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  refine le_trans (b:=∑ _u ∈ b, Nat.choose 46 2) (sum_le_sum fun u hu => ?_) ?_
  · exact (contains _).trans (by rw [(mem_filter.mp hu).2])
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans_eq
      (by rw [card_powersetCard,card_univ,card_slot]))

def conflict (s : Family) := pool.filter fun t => 16 < (s ∩ t).card

lemma conflict_le {s : Family} (hs : s ∈ pool) :
    (conflict s).card ≤ Nat.choose 20 17 * Nat.choose 47 3 := by
  have h : conflict s ⊆ (powersetCard 17 s).biUnion includeAll := by
    intro t ht
    rw [conflict,mem_filter] at ht
    have e := exists_subset_card_eq (Nat.succ_le_of_lt ht.2)
    rw [mem_biUnion]
    refine ⟨e.choose,?_,?_⟩
    · rw [mem_powersetCard]
      exact ⟨e.choose_spec.1.trans inter_subset_left,e.choose_spec.2⟩
    · rw [includeAll,mem_filter]
      exact ⟨ht.1,e.choose_spec.1.trans inter_subset_right⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  refine le_trans (b:=∑ _u ∈ powersetCard 17 s, Nat.choose 47 3)
    (sum_le_sum fun u hu => ?_) ?_
  · exact (contains u).trans (by rw [(mem_powersetCard.mp hu).2])
  · rw [sum_const,smul_eq_mul,card_powersetCard,(mem_pool _).mp hs]
variable {n : ℕ}

def avoidSelf := (univ.erase (0:Slot)).biUnion loop

def avoidOld (I : Fin n → Family) :=
  (univ : Finset (Fin n × Slot)).biUnion fun j => conflict (shift j.2 (I j.1))

def usable (I : Fin n → Family) := pool \ (avoidSelf ∪ avoidOld I)

def Clean (s : Family) := ∀ a : Slot, a ≠ 0 → (shift a s ∩ s).card ≤ 16

lemma legal {I : Fin n → Family} {s : Family} :
    s ∈ usable I ↔ s ∈ pool ∧ Clean s ∧ ∀ j a, (shift a (I j) ∩ s).card ≤ 16 := by
  simp only [usable,mem_sdiff,avoidSelf,mem_union,loop,mem_biUnion,mem_erase,
    mem_univ,and_true,mem_filter,avoidOld,conflict,true_and,Clean]
  by_cases h : s ∈ pool
  · simp only [h,true_and,not_or,not_exists,not_and,not_lt,Prod.forall]
  · simp [h]

lemma self_le :
    avoidSelf.card ≤ 63 * (Nat.choose 64 9 * Nat.choose 46 2) := by
  refine card_biUnion_le.trans ?_
  refine le_trans (sum_le_sum fun a h => loop_le (mem_erase.mp h).1) ?_
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,card_slot,smul_eq_mul]

lemma old_le {I : Fin n → Family} (hn : n ≤ 826376) (h : ∀ j, I j ∈ pool) :
    (avoidOld I).card ≤ 52888064 * (Nat.choose 20 17 * Nat.choose 47 3) := by
  refine card_biUnion_le.trans ?_
  have z (a : Slot) (j : Fin n) : shift a (I j) ∈ pool := by
    rw [mem_pool,shifted,← mem_pool]
    exact h j
  refine le_trans (sum_le_sum fun a _ => conflict_le (z a.2 a.1)) ?_
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,card_slot,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 64 hn)

end MIPStar.GapFormal.HalfGap.Incidence
end
