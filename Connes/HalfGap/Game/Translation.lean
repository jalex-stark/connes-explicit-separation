import Connes.HalfGap.Base
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Lemmas.FlagBounds

/-! The joint translations of the seed array form a unitary representation. -/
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
open ScalePrice.Passage
variable {V ι κ : Type} [AddCommGroup V] [Fintype V] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (X : Projectors V ι) (Y : Projectors V κ)
    (p : Twist V)

def motion (k : V) := move X p k ⊗ₖ move Y p k

lemma move_mul (i j : V) : move X p i * move X p j = move X p (i+j) := by
  rw [move,move,move,obs_mul]
  exact congrArg (obs X) (funext fun _ => (p.right _ i j).symm)

lemma law (i j : V) : motion X Y p i * motion X Y p j = motion X Y p (i+j) := by
  rw [motion,motion,motion,← mul_kronecker_mul,move_mul,move_mul]

lemma unit (i : V) : (motion X Y p i)ᴴ * motion X Y p i = 1 := by
  rw [motion,conjTranspose_kronecker,← mul_kronecker_mul,move,move,
    obs_unit,obs_unit,one_kronecker_one]

lemma stationary (x : V → ι × κ → ℂ) (h : ∀ i : V, i+i = 0) (r s : V) :
    shiftedVector X Y p (project (motion X Y p) x r) r s =
    project (motion X Y p) x s := by
  have e := congrFun (fixed _ (law X Y p) x (s+r)) s
  rw [applyShift,← add_assoc,h,zero_add] at e
  exact e

end MIPStar.GapFormal.HalfGap.North
end

/-! The averaged recovered loss is a quadratic form between zero and the total mass. -/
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
variable {V C ι : Type} [Fintype V] [Fintype C] [DecidableEq C]
    [Fintype ι] [DecidableEq ι] (M N : V → V → Projectors C ι)
    (x y : V → ι → ℂ)

def compared (P Q : Projectors C ι) (v w : ι → ℂ) :=
  ∑ b, ∑ a, if mismatch a b then ip (P.E a *ᵥ Q.E b *ᵥ v) (P.E a *ᵥ Q.E b *ᵥ w) else 0

lemma risk_line (P Q : Projectors C ι) (v w : ι → ℂ) (t : ℝ) :
    risk P Q (v-t • w) mismatch =
    risk P Q v mismatch-2*(t*compared P Q v w)+t^2*risk P Q w mismatch := by
  simp only [risk,compared,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  split <;> simp only [mul_zero,mulVec_sub,mulVec_smul,sq_sub,ip_smul_r,sq_scale] <;> ring

lemma risk_total (P Q : Projectors C ι) (v : ι → ℂ) : risk P Q v mismatch ≤ N₂ v := by
  calc
    _ ≤ ∑ b, ∑ a, N₂ (P.E a *ᵥ Q.E b *ᵥ v) := sum_le_sum fun b _ =>
      sum_le_sum fun a _ => by split; exact le_rfl; exact sq_nonnegative _
    _ = _ := by simp only [ScalePrice.Travel.total]
variable [AddCommGroup V]

def testLoss := (U V).E fun k => (U V).E fun l =>
  ∑ s, risk (M k s) (N l s) (x s) mismatch

def crossLoss := (U V).E fun k => (U V).E fun l =>
  ∑ s, compared (M k s) (N l s) (x s) (y s)

lemma test_nn : 0 ≤ testLoss M N x := Draw.nn _ fun _ => Draw.nn _ fun _ =>
  sum_nonneg fun _ _ => risk_nn _ _ _ _

lemma test_le : testLoss M N x ≤ mass x :=
  cap _ fun _ => cap _ fun _ => sum_le_sum fun _ _ => risk_total ..

lemma test_line (t : ℝ) : testLoss M N (x-t • y) =
    testLoss M N x-2*(t*crossLoss M N x y)+t^2*testLoss M N y := by
  simp only [testLoss,crossLoss,Pi.sub_apply,Pi.smul_apply,risk_line,sum_sub_distrib,
    sum_add_distrib,← mul_sum,Draw.add,Draw.sub,Draw.scale]

end MIPStar.GapFormal.HalfGap.North
end

/-! Normalizing the invariant state with the improved displacement coefficient. -/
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
variable {V C ι : Type} [Fintype V] [Fintype C] [DecidableEq C]
    [Fintype ι] [DecidableEq ι] (M N : V → V → Projectors C ι)
    (x y : V → ι → ℂ)
variable [AddCommGroup V]

lemma angle_bound {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (gap : δ*mass x ≤ testLoss M N x) (ortho : dot x (x-y) = 0) :
    √(testLoss M N x) ≤ √(1-δ)*√(mass (x-y))+√(testLoss M N y) := by
  let w := x-y
  have lo (t : ℝ) := test_nn M N (x-t • w)
  have hi (t : ℝ) := test_le M N (x-t • w)
  have h : dot x w = 0 := ortho
  simp only [test_line,mass_line,h,mul_zero,sub_zero] at lo hi
  have a := angle hd hd' (mass_nn x) (mass_nn w) (test_nn M N w) gap lo hi
  have e := test_line M N x w 1
  rw [one_smul,one_mul,one_pow,one_mul,show x-w = y by exact sub_sub_cancel ..] at e
  rw [← e] at a
  exact a

theorem normalize {δ a b p : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ha : 0 ≤ a)
    (size : p-a^2 ≤ mass x) (displ : mass (x-y) ≤ a^2)
    (gap : δ*mass x ≤ testLoss M N x) (ortho : dot x (x-y) = 0)
    (h : √(testLoss M N y) ≤ b) :
    δ*p ≤ (√(1-δ)*a+b)^2+δ*a^2 := by
  have e := angle_bound M N x y hd hd' gap ortho
  have u := (sqrt_le_iff.mpr (And.intro ha displ))
  have d := (sqrt_le_iff.mp
    (e.trans (add_le_add (mul_le_mul_of_nonneg_left u (sqrt_nonneg _)) h))).2
  linarith only [d,gap,mul_le_mul_of_nonneg_left size hd]

end MIPStar.GapFormal.HalfGap.North
end

/-! Lift independent private strategies to the invariant array and use the old gap. -/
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
open ScalePrice.Passage
open ScalePrice.Channel.Actor (left right pvm)
variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (J : Projectors A ι) (L : Projectors B κ) (X : Projectors V ι) (Y : Projectors V κ)
    (p : Twist V) (d : Fiber p T.ask T.scheme) (e : Fiber p S.ask S.scheme)
    (x y : V → ι × κ → ℂ) {δ : ℝ}
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)
local notation "tst" => testLoss (shift T f (pvm lft J) (pvm lft X))
    (shift S g (pvm rgt L) (pvm rgt Y))
include d e

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
lemma shared_gap (twice : ∀ i : V, i+i = 0) (h : Prior T.ask S.ask f g δ) :
    δ*mass (project (motion X Y p) x) ≤ tst (project (motion X Y p) x) := by
  let w := project (motion X Y p) x
  have b (r : V) := private_gap T S f g J L X Y p d e (w r) h r
  rw [mass,mul_sum]
  refine (sum_le_sum (s:=univ) fun r _ => b r).trans (le_of_eq ?_)
  rw [← Draw.sum]
  change run T S f g J L X Y (fun r => shiftedVector X Y p (w r) r) = _
  have eq : (fun r => shiftedVector X Y p (w r) r) = fun _ : V => w :=
    funext fun r => funext fun s => stationary X Y p x twice r s
  rw [eq,unroll]
  simp only [testLoss,unlift,w]

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
theorem north {a b n : ℝ} (twice : ∀ i : V, i+i = 0) (h : Prior T.ask S.ask f g δ)
    (hx : mass x = n) (hy : mass y = n)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ha : 0 ≤ a)
    (hc : (U V).E (fun k => mass (x-applyShift (motion X Y p) y k)) ≤ 2*a^2)
    (cost : √(tst (midpoint x y)) ≤ b) :
    δ*n ≤ (√(1-δ)*a+b)^2+δ*a^2 := by
  have u := unit X Y p
  have l := law X Y p
  obtain ⟨z,r⟩ := invariant _ l u x y hx hy hc
  exact normalize _ _ _ _ hd hd' ha z r
    (shared_gap T S f g J L X Y p d e _ twice h)
    (projected_perp _ l u _) cost

end MIPStar.GapFormal.HalfGap.North
end

/-! Character orthogonality with redundant kernel labels. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Mirror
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
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

omit [Fintype Q] [DecidableEq Q] [DecidableEq V] in
lemma parity_ip (q : Q) (u w : V) :
    (U V).E (fun k => sign K q u k*sign K q w k) =
      if K.mark q u = K.mark q w then 1 else 0 := by
  split
  next h =>
    simp only [sign,h,← pow_two]
    exact (Draw.cong _ (g:=fun _ => (1:ℝ)) (fun k => sign_sq K q w k)).trans
      (Draw.const ..)
  next h =>
    have off : ∃ k, (K.mark q u k ^^ K.mark q w k) = true := by
      obtain ⟨k,t⟩ := Function.ne_iff.mp h
      exact ⟨k,by revert t; cases K.mark q u k <;> cases K.mark q w k <;> simp⟩
    simpa only [sgn_xor] using parity_mean_zero ((K.linear q u).xor (K.linear q w)) off

def paidSame (a : Z) : ℝ :=
  if a = z then 0 else if a.1 = z.1 then
    if K.mark z.1 a.2 = K.mark z.1 z.2 then 1 else 0
  else -1

def paidOther (a : Z) : ℝ :=
  if a.1 = z.1 ∧ K.mark z.1 a.2 ≠ K.mark z.1 z.2 then 1 else 0

omit [Fintype Q] in
lemma split_flag (a : Z) :
    paidSame K z a ^ 2 + paidOther K z a ^ 2 = if a = z then 0 else 1 := by
  by_cases h : a = z
  · subst a
    simp [paidSame,paidOther]
  unfold paidSame paidOther
  simp only [if_neg h]
  split_ifs <;> norm_num <;> tauto

omit [Fintype Q] in
lemma aggregate_flag (a : Z) :
    (if a.1 = z.1 then (0:ℝ) else 1) ≤ paidSame K z a ^ 2 := by
  split
  · exact sq_nonneg _
  next h =>
    rw [paidSame,if_neg (fun v => h (congrArg Prod.fst v)),if_neg h]
    norm_num

end MIPStar.GapFormal.HalfGap.Mirror
end

/-! Charge all labels with the matching restricted character at the smaller price. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Mirror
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
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

def same := ∑ a, (paidSame K z a)^2*N₂ (J.E a *ᵥ v)

def rest := ∑ a, (paidOther K z a)^2*N₂ (J.E a *ᵥ v)

lemma same_nn : 0 ≤ same K J v z :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonnegative _)

omit [DecidableEq V] in
lemma rest_nn : 0 ≤ rest K J v z :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonnegative _)

lemma aggregate : same K J v z + rest K J v z = ScalePrice.Travel.other J v z := by
  simp only [same,rest,ScalePrice.Travel.other,← sum_add_distrib,← add_mul,split_flag,ite_mul,zero_mul,one_mul]

lemma covers : ScalePrice.Travel.other (group J Prod.fst) v z.1 ≤ same K J v z := by
  rw [missed,same]
  refine sum_le_sum fun a _ => ?_
  simpa only [ite_mul,zero_mul,one_mul] using
    mul_le_mul_of_nonneg_right (aggregate_flag K z a) (sq_nonnegative (J.E a *ᵥ v))

omit [Fintype Q] in
lemma coeff_bound (a : Z) :
    (U V).E (fun k => (coeff K z.1 k a - sign K z.1 z.2 k*mid z a)^2) ≤
      ((paidSame K z a)^2 + 5*(paidOther K z a)^2)/4 := by
  by_cases e : a = z
  · subst a
    simp [coeff,paidSame,paidOther,mid,Draw.const]
  by_cases h : a.1 = z.1
  · by_cases r : K.mark z.1 a.2 = K.mark z.1 z.2
    · simp only [coeff,paidSame,paidOther,h,e,r,if_true,if_false,mid,ne_eq,
        not_true_eq_false,and_false]
      have y (k : V) : (sign K z.1 a.2 k-sign K z.1 z.2 k*(1/2))^2 = 1/4 := by
        rw [show sign K z.1 a.2 k = sign K z.1 z.2 k by simp [sign,r]]
        linarith only [sign_sq K z.1 z.2 k]
      simp only [y,Draw.const]
      norm_num
    · simp only [coeff,paidSame,paidOther,h,e,r,if_true,if_false,mid,ne_eq,
        not_false_eq_true,and_self]
      linarith only [sign_mid K z.1 a.2 z.2]
  · simp only [coeff,paidSame,paidOther,mid,if_neg e,h,false_and,
      if_false,zero_sub,neg_sq,mul_pow,sign_sq,Draw.const]
    norm_num

lemma error_avg :
    (U V).E (fun k => N₂ (deviation K J v z k)) ≤ (same K J v z + 5*rest K J v z)/4 := by
  simp only [deviation,signed,center,← diag_scale,← ScalePrice.Travel.diag_sub,diag_sq]
  rw [Draw.sum,same,rest,mul_sum,← sum_add_distrib,Finset.sum_div]
  refine sum_le_sum fun a _ => ?_
  rw [Draw.scale']
  exact (mul_le_mul_of_nonneg_right (coeff_bound K z a)
    (sq_nonnegative _)).trans_eq (by ring)

end MIPStar.GapFormal.HalfGap.Mirror
end

/-! The averaged cross term is a difference of two fixed diagonal multipliers. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Mirror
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
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

def tariff (k u : V) (a : Z) :=
  sign K z.1 u k*((if a.1 = z.1 then 1 else 0)-mid z a) -
    (coeff K z.1 k a - sign K z.1 z.2 k*mid z a)

def chosen (u : V) (a : Z) :=
  if K.mark z.1 a.2 = K.mark z.1 u then paidOther K z a else 0

omit [Fintype Q] in
lemma matching (u : V) (ne : K.mark z.1 u ≠ K.mark z.1 z.2) (a : Z)
    (h : a.1 = z.1) :
    (U V).E (fun k => delta K z k u*tariff K z k u a) =
      paidSame K z a - chosen K z u a := by
  by_cases e : a = z
  · subst a
    simp [tariff,mid,coeff,paidSame,chosen,paidOther,Draw.const]
  have g (k : V) : delta K z k u*tariff K z k u a =
      sign K z.1 a.2 k*sign K z.1 z.2 k-sign K z.1 a.2 k*sign K z.1 u k := by
    rw [delta,tariff,coeff,mid,if_pos h,if_pos h,if_neg e]
    linarith only [sign_sq K z.1 u k,sign_sq K z.1 z.2 k]
  simp only [g,Draw.sub,parity_ip,paidSame,chosen,paidOther,if_neg e,if_pos h]
  by_cases q : K.mark z.1 a.2 = K.mark z.1 u
  · simp [q,ne,h]
  · simp [q]

omit [Fintype Q] in
lemma other_question (u : V) (ne : K.mark z.1 u ≠ K.mark z.1 z.2) (a : Z)
    (h : a.1 ≠ z.1) :
    (U V).E (fun k => delta K z k u*tariff K z k u a) =
      paidSame K z a - chosen K z u a := by
  have g (k : V) : delta K z k u*tariff K z k u a =
      sign K z.1 u k*sign K z.1 z.2 k-1 := by
    rw [delta,tariff,coeff,mid,if_neg h,if_neg h,if_neg (fun e => h (congrArg Prod.fst e))]
    linarith only [sign_sq K z.1 u k,sign_sq K z.1 z.2 k]
  simp [g,Draw.sub,Draw.const,parity_ip,paidSame,chosen,paidOther,ne,h,
    show a ≠ z from fun e => h (congrArg Prod.fst e)]

lemma unmix (u : V) (ne : K.mark z.1 u ≠ K.mark z.1 z.2) (a : Z) :
    (U V).E (fun k => delta K z k u*tariff K z k u a) =
      paidSame K z a - chosen K z u a := by
  by_cases e : a.1 = z.1
  · exact matching K z u ne a e
  · exact other_question K z u ne a e

end MIPStar.GapFormal.HalfGap.Mirror
end

/-! Resolve the cross term before bounding by quadratic expressions. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Mirror
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset hiding diag
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

def first (k u : V) :=
  sign K z.1 u k • (X.E u *ᵥ (branch J z.1 - center J z) *ᵥ v) -
    X.E u *ᵥ deviation K J v z k

def second (u : V) := X.E u *ᵥ leftOver K J v z (pick K z u)

def low (u : V) := X.E u *ᵥ diag J (paidSame K z) *ᵥ v

def high (u : V) := X.E u *ᵥ diag J (chosen K z u) *ᵥ v

lemma first_eq (k u : V) :
    first K J X v z k u = X.E u *ᵥ diag J (tariff K z k u) *ᵥ v := by
  unfold tariff
  simp only [ScalePrice.Travel.diag_sub,diag_scale,← part_diag J Prod.fst,
    Matrix.sub_mulVec,smul_mulVec,
    mulVec_sub,mulVec_smul,first,deviation,branch,center,signed]

omit [AddCommGroup V] [DecidableEq Q] [DecidableEq V] in
lemma expand (B : Op ι) (d : ι → ℂ) (f : Z → ℝ) :
    ip d (B *ᵥ diag J f *ᵥ v) = ∑ a, f a * ip d (B *ᵥ J.E a *ᵥ v) := by
  simp only [diag,sum_mulVec,smul_mulVec,mulVec_sum,mulVec_smul,ip_sum_r,ip_smul_r]

lemma mixed (u : V) (ne : K.mark z.1 u ≠ K.mark z.1 z.2) (d : ι → ℂ) :
    (U V).E (fun k => ip (first K J X v z k u) (delta K z k u • d)) =
      ip d (low K J X v z u) - ip d (high K J X v z u) := by
  simp only [first_eq,ip_smul_r,ip_sym _ d,expand,Finset.mul_sum,
    ← mul_assoc,Draw.sum,Draw.scale',unmix K z u ne,low,high,sub_mul,sum_sub_distrib]

lemma head_sum :
    (U V).E (fun k => ∑ u, N₂ (first K J X v z k u)) ≤
      (1+1.15)*(ScalePrice.Travel.other J v z/4)+(1+1/1.15)*((same K J v z+5*rest K J v z)/4) := by
  have g (x y : ι → ℂ) : N₂ (x-y) ≤ (1+1.15)*N₂ x+(1+1/1.15)*N₂ y := by
    have k := sq_nonnegative ((1.15:ℝ) • x-(-1:ℝ) • y)
    rw [sq_sub,sq_scale,sq_scale,ip_smul_l,ip_smul_r] at k
    rw [sq_sub]
    linarith only [k]
  unfold first
  refine ((U V).mono fun k => sum_le_sum fun u _ => g _ _).trans ?_
  simp only [sq_scale,sign_sq,one_mul,sum_add_distrib,← mul_sum,ScalePrice.Travel.total,branch,midway,
    Draw.add,Draw.const,Draw.scale]
  linarith only [error_avg K J v z]

lemma low_total : ∑ u, N₂ (low K J X v z u) = same K J v z := by
  rw [same,← diag_sq]
  exact ScalePrice.Travel.total X _

lemma high_total : ∑ u, N₂ (high K J X v z u) ≤ rest K J v z := by
  let g (b : V → Bool) (a : Z) :=
    if K.mark z.1 a.2 = b then paidOther K z a else 0
  calc
    _ ≤ ∑ u, ∑ b : V → Bool, N₂ (X.E u *ᵥ diag J (g b) *ᵥ v) :=
      sum_le_sum fun u _ => single_le_sum
        (f:=fun b => N₂ (X.E u *ᵥ diag J (g b) *ᵥ v))
        (fun _ _ => sq_nonnegative _) (mem_univ (K.mark z.1 u))
    _ = _ := by
      rw [sum_comm]
      simp only [ScalePrice.Travel.total,diag_sq]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      simp [g,ite_pow]

omit [DecidableEq ι] in
lemma young (a b d : ι → ℂ) :
    -2*(ip d a-ip d b) ≤ 3/(2*1.66)*N₂ a+3/(2*0.49)*N₂ b+
      (2*(1.66+0.49)/3)*N₂ d := by
  have x := sq_nonnegative (d-(-(3/(2*1.66)):ℝ) • a)
  have y := sq_nonnegative (d-(3/(2*0.49):ℝ) • b)
  rw [sq_sub,sq_scale,ip_smul_r] at x y
  linarith only [x,y]

lemma local_cross (u : V) :
    -2*(U V).E (fun k => ip (first K J X v z k u) (delta K z k u • second K J X v z u))
      ≤ 3/(2*1.66)*N₂ (low K J X v z u)+3/(2*0.49)*N₂ (high K J X v z u)+
      (2*(1.66+0.49)/3)*N₂ (second K J X v z u) := by
  by_cases e : K.mark z.1 u = K.mark z.1 z.2
  · have k (a : V) : delta K z a u = 0 := by simp [delta,sign,e]
    simp only [k,ip_smul_r,zero_mul,Draw.const,mul_zero]
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonnegative _))
      (mul_nonneg (by norm_num) (sq_nonnegative _))) (mul_nonneg (by norm_num) (sq_nonnegative _))
  · rw [mixed K J X v z u e]
    exact young ..

end MIPStar.GapFormal.HalfGap.Mirror
end

/-! A 2.92 root price for the mirror, also when several labels induce one sign. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Mirror
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_sub_l ip_sub_r ip_sym ip_smul_l ip_smul_r ip_adj
  ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul mismatch)
open ScalePrice.Travel
open Matrix hiding diag
open Finset hiding diag
open Real hiding sign
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

lemma step_sq (u : V) :
    (U V).E (fun k => N₂ (residue K J X v z k u)) ≤
      (U V).E (fun k => N₂ (first K J X v z k u))+
      3/(2*1.66)*N₂ (low K J X v z u)+3/(2*0.49)*N₂ (high K J X v z u)+
      (2+2*(1.66+0.49)/3)*N₂ (second K J X v z u) := by
  have h (k : V) : residue K J X v z k u =
      first K J X v z k u - delta K z k u • second K J X v z u :=
    rearranged K J X v z k u
  simp only [h,sq_sub,sq_scale,Draw.add,Draw.sub,Draw.scale,Draw.scale']
  have k : (U V).E (fun k => (delta K z k u)^2) ≤ 2 := sign_diff K _ _ _
  have r := mul_le_mul_of_nonneg_right k (sq_nonnegative (second K J X v z u))
  linarith only [local_cross K J X v z u,r]

theorem three_blocks :
    4*ScalePrice.Travel.other (group J Prod.fst) v z.1 +
    (U V).E (fun k => ∑ u, N₂ (residue K J X v z k u)) ≤
    2.92^2*ScalePrice.Travel.other J v z := by
  have h := sum_le_sum (s:=univ) fun u _ => step_sq K J X v z u
  simp only [sum_add_distrib,← mul_sum,← Draw.sum,low_total] at h
  have e : ∑ u, N₂ (second K J X v z u) ≤ 3*(ScalePrice.Travel.other J v z/4) :=
    ScalePrice.Travel.selected K J X v z
  linarith only [h,e,same_nn K J v z,rest_nn K J v z,covers K J v z,
    aggregate K J v z,high_total K J X v z,head_sum K J X v z]

end MIPStar.GapFormal.HalfGap.Mirror
end
