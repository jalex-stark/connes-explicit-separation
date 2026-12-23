import Connes.HalfGap.Base
import Connes.HalfGap.Game.Arrange
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Corner
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.Samples

/-! Two-term logarithm certificates for the prefix and edge lists. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Lists
open Signal Finset ScalePrice.Lists
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
local notation "U" => Draw.uniform
open Real

/-- Compare the exponential costs without exponentiating large integers. -/
def Enough (m k n : ℕ) (u x : ℝ) :=
  m * log 2 + n * ((x-1) * (k:ℝ)⁻¹) < n * (u * log x)

lemma small : Enough 720 256 (2^24) 0.0043983 1.126 := by
  have t := sum_range_le_log_div (x:=63/1063) (by norm_num) (by norm_num) 2
  rw [show (1+63/1063:ℝ)/(1-63/1063) = 1.126 by norm_num] at t
  unfold Enough
  norm_num [Finset.sum_range_succ] at t ⊢
  linarith only [t,log_two_lt_d9]

lemma big : Enough (36*16966324826223844) (2^18) (2^66) 0.0012058 320 := by
  have t := sum_range_le_log_div (x:=1/9) (by norm_num) (by norm_num) 2
  rw [show (1+1/9:ℝ)/(1-1/9) = 5/4 by norm_num] at t
  have a : log 320 = 8*log 2 + log (5/4) := by
    nth_rw 1 [show (320:ℝ) = 2^8*(5/4) by norm_num]
    rw [log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  unfold Enough
  rw [a]
  norm_num [Finset.sum_range_succ] at t ⊢
  linarith only [t,log_two_lt_d9,log_two_gt_d9]
end MIPStar.GapFormal.HalfGap.Lists
end

/-! One list avoids excessive collisions simultaneously on the required differences. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Lists
open Signal Finset ScalePrice.Lists
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
local notation "U" => Draw.uniform
open Real

lemma simultaneous {A B : Type} [Fintype A] [Fintype B] (p : Draw A)
    (f : A → B → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    {m : ℕ} {u r : ℝ} (hb : Fintype.card B ≤ 2^m)
    (hm : ∀ b, p.E (fun a => f a b) ≤ exp r)
    (e : m*log 2+r < u) : ∃ a, ∀ b, f a b < exp u := by
  have h : p.E (fun a => ∑ b, f a b) < exp u := by
    rw [Draw.sum]
    refine lt_of_le_of_lt (sum_le_sum (s:=univ) fun b _ => hm b) ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (Fintype.card B:ℝ) ≤ 2^m by exact_mod_cast hb) (exp_pos r).le) ?_
    rw [← exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul,← exp_add]
    exact exp_lt_exp.mpr e
  by_contra! a
  apply h.not_ge
  conv_lhs => rw [← p.const (exp u)]
  apply p.mono
  intro i
  obtain ⟨j,b⟩ := a i
  exact b.trans (single_le_sum (fun k _ => hf i k) (mem_univ j))
variable (K : Type) {V : Type} (T : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup T] [Module K T] [Fintype T] [Fintype (V →ₗ[K] T)] [DecidableEq T]
    {x : ℝ}

lemma one_factor {v : V} (h : v ≠ 0) :
    (U (V →ₗ[K] T)).E (fun g => if g v = 0 then x else 1) =
      1 + (x-1)*(Fintype.card T : ℝ)⁻¹ := by
  rw [← hit K T h,← Draw.scale,← (U (V →ₗ[K] T)).const 1,← Draw.add]
  exact Draw.cong _ fun g => by split <;> simp [Draw.const]
variable (I : Type) [Fintype I] [Nonempty I]

omit [Nonempty I] in
lemma exp_cost (hx : 1 < x) {v : V} (h : v ≠ 0) :
    (U (I → V →ₗ[K] T)).E (fun f => x^count (fun g => g v = 0) f) ≤
      exp (Fintype.card I * ((x-1)*(Fintype.card T:ℝ)⁻¹)) := by
  have w (f : I → V →ₗ[K] T) :
      x^count (fun g => g v = 0) f = ∏ i, if f i v = 0 then x else 1 := by
    rw [← prod_filter,prod_const]
    rfl
  simp_rw [w]
  rw [ScalePrice.Lists.independent I (fun g : V →ₗ[K] T => if g v = 0 then x else 1),
    one_factor K T h,Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · have : 0 < x-1 := by linarith
    positivity
  · rw [add_comm]
    exact add_one_le_exp _

theorem choose {B : Type} [Fintype B] (z : B → V) {m : ℕ} {u : ℝ}
    (hb : Fintype.card B ≤ 2^m) (hx : 1 < x)
    (a : Enough m (Fintype.card T) (Fintype.card I) u x) :
    ∃ f : I → V →ₗ[K] T, ∀ b, z b ≠ 0 →
      (count (fun g => g (z b) = 0) f : ℝ) < Fintype.card I * u := by
  let C := fun (f : I → V →ₗ[K] T) b =>
    if z b = 0 then 0 else x^count (fun g => g (z b) = 0) f
  have hx' : 0 < x := zero_lt_one.trans hx
  have nn : ∀ f b, 0 ≤ C f b := by intros; unfold C; split <;> positivity
  have bound (b : B) : (U (I → V →ₗ[K] T)).E (fun f => C f b) ≤
      exp (Fintype.card I * ((x-1)*(Fintype.card T:ℝ)⁻¹)) := by
    by_cases h : z b = 0
    · simp only [C,if_pos h,Draw.const]
      exact (exp_pos _).le
    · simp only [C,if_neg h]
      exact exp_cost K T I hx h
  obtain ⟨f,t⟩ := simultaneous _ C nn hb bound a
  refine ⟨f,fun b h => ?_⟩
  have e := t b
  simp only [C,if_neg h] at e
  have j := log_lt_log (by positivity) e
  rw [log_pow,log_exp,← mul_assoc] at j
  exact lt_of_mul_lt_mul_right j (log_pos hx).le
end MIPStar.GapFormal.HalfGap.Lists
end

/-! The union bound costs 36J bits per edge, independent of the number of equations. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Lists
open Signal Finset ScalePrice.Lists
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
local notation "U" => Draw.uniform
open Wire Codes

lemma rate_of_count {I : Type} [Fintype I] [Nonempty I] (p : I → Prop) [DecidablePred p]
    {u : ℝ} (h : (#{i | p i} : ℝ) < Fintype.card I * u) :
    (U I).E (fun i => if p i then 1 else 0) ≤ u := by
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h.le

abbrev Byte := Fin 8 → ZMod 2
variable {F : Type} [Field F] [Fintype F] (q : Fintype.card F = 2^18)

include q in
theorem hashes [CharP F 2] :
    ∃ m : Index → Wire.Report F → Fin 256, HS.Collision (U Index) m 0.0043983 := by
  letI := ZMod.algebra F 2
  letI := Fintype.ofInjective
    (fun f : Wire.Report F →ₗ[ZMod 2] Byte => (f : Wire.Report F → Byte)) DFunLike.coe_injective
  have a : Fintype.card Byte = 256 := by
    simp only [Byte,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    decide
  have b : Fintype.card (Wire.Report F) ≤ 2^720 := by
    rw [Fintype.card_fun,Fintype.card_fin,q,← pow_mul]
  have h := small
  rw [← a,← Fintype.card_fin (2^24)] at h
  obtain ⟨v,k⟩ := choose (ZMod 2) Byte Index (id : Wire.Report F → Wire.Report F) b
    (by norm_num) h
  let e : Byte ≃ Fin 256 := Fintype.equivOfCardEq (by rw [a,Fintype.card_fin])
  refine ⟨fun i x => e (v i x),fun x y n => rate_of_count _ ?_⟩
  simpa only [count,id_eq,map_sub,sub_eq_zero,e.injective.eq_iff] using
    k (x-y) (sub_ne_zero.mpr n)
variable {E : Fin 14 ↪ F} {s : Fin 17 ↪ F} (D : Sites E s)

include q in
lemma record_pairs :
    Fintype.card (D.Record × D.Record) ≤ 2^(36*16966324826223844) := by
  rw [Fintype.card_prod,Fintype.card_fun,q,D.counts.1,← pow_add,← pow_mul]

include q in
theorem weights {V : Type} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq F]
    (f g : D.Record → V) :
    ∃ m : Weight → V →ₗ[F] F, ∀ u v, f u ≠ g v →
      (U Weight).E (fun i => if m i (f u) = m i (g v) then 1 else 0) ≤ 0.0012058 := by
  letI := Fintype.ofInjective (fun f : V →ₗ[F] F => (f : V → F)) DFunLike.coe_injective
  have h := big
  rw [← q,← Fintype.card_fin (2^66)] at h
  obtain ⟨m,hm⟩ := choose F F Weight (fun x : D.Record × D.Record => f x.1 - g x.2)
    (record_pairs q D) (by norm_num) h
  refine ⟨m,fun u v e => rate_of_count _ ?_⟩
  simpa only [count,map_sub,sub_eq_zero] using hm (u,v) (sub_ne_zero.mpr e)

end MIPStar.GapFormal.HalfGap.Lists
end

/-! Every weighted local comparison is a sum of degree-at-most-39 expressions. -/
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
open Codes Chip
variable {I T : Type} [Fintype T] [Fintype F] {E : Fin 14 ↪ F} {s : Fin 17 ↪ F}
    {D : Sites E s} (p : D.Address I)

lemma express {v : (I → Chunk F) → F} (h : Formula v) :
    ∃ g, Represents D (fun x => v (p.load x)) g := by
  induction h with
  | const c => exact constant D c
  | read i j => exact projection D p i j
  | product i j k => exact product D p i j k
  | add _ _ a b =>
    obtain ⟨g,eg⟩ := a
    obtain ⟨r,er⟩ := b
    refine ⟨fun z u => g z u+r z u,fun f hf => ?_⟩
    have x := eg f hf
    have y := er f hf
    exact ⟨fun i z => (x.1 i z).add (y.1 i z),sum_add_distrib.trans (congrArg₂ (·+·) x.2 y.2)⟩
  | scale c _ a =>
    obtain ⟨g,eg⟩ := a
    refine ⟨fun z u => c*g z u,fun f hf => ?_⟩
    have x := eg f hf
    exact ⟨fun i z => (Degree.const 0 c).mul (x.1 i z),
      (mul_sum _ _ _).symm.trans (congrArg (c*·) x.2)⟩
  | @sum T _ v _ a =>
    choose g eg using a
    refine ⟨fun z u => ∑ i, g i z u,fun f hf => ?_⟩
    constructor
    · exact fun i z => Degree.sum (v:=fun j t => applyAt E s f (g j) (Function.update z i t))
        (fun j => (eg j f hf).1 i z)
    · simp only [applyAt]
      rw [sum_comm]
      exact sum_congr rfl (fun j _ => (eg j f hf).2)

lemma linear {u : T → (I → Chunk F) → F} (h : ∀ i, Formula (u i))
    (m : (T → F) →ₗ[F] F) :
    ∃ g, Represents D (fun x => m (fun i => u i (p.load x))) g := by
  have e (x) : m (fun i => u i x) = ∑ i, m (Pi.single i 1)*u i x := by
    conv_lhs => rw [pi_eq_sum_univ' (fun i => u i x)]
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  simp_rw [e]
  exact express p (.sum (f:=fun i x => m (Pi.single i 1)*u i x) fun i => .scale _ (h i))
end MIPStar.GapFormal.HalfGap.SumTest
end

/-! A common weight turns every discrepancy vector into one scalar on either side. -/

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
open Codes Chip Signal
variable [Fintype F] {E : Fin 14 ↪ F} {s : Fin 17 ↪ F}
    {D : Sites E s} {X Y : Type}

abbrev Scalar (D : Sites E s) := D.Record → F

/-- A single comparison tested by a common 66-bit weight. -/
structure Dual [DecidableEq F] (l : Instrument D X) (r : Instrument D Y) (P Q : X → Y → Prop) where
  left : Weight → Scalar D
  right : Weight → Scalar D
  a : ∀ i, ∃ g, Represents D (left i) g
  b : ∀ i, ∃ g, Represents D (right i) g
  yes : ∀ x y, P x y → ∀ i, left i (l.pack x) = right i (r.pack y)
  miss : ∀ u v, ¬Q (l.read u) (r.read v) →
    (Draw.uniform Weight).E (fun i => if left i u = right i v then 1 else 0) ≤ 0.0012058

lemma draw [DecidableEq F] (q : Fintype.card F = 2^18)
    {l : Instrument D X} {r : Instrument D Y} {P Q : X → Y → Prop}
    (h : Matchup l r P Q) : Nonempty (Dual l r P Q) := by
  let f := fun u i => h.A i (l.p.load u)
  let g := fun v i => h.B i (r.p.load v)
  obtain ⟨m,hm⟩ := Lists.weights q D f g
  refine ⟨⟨fun i u => m i (f u),fun i v => m i (g v),
    fun i => linear l.p h.ca (m i),fun i => linear r.p h.cb (m i),?_,?_⟩⟩
  · intro x y a i
    apply congrArg (m i)
    unfold f g
    rw [l.honest,r.honest]
    exact funext (h.yes x y a)
  · intro u v ne
    exact hm u v (fun e => ne (h.check u v (congrFun e)))
end MIPStar.GapFormal.HalfGap.SumTest
end

/-! The ordered prompts carry the same weight in a fixed color order. -/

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
variable [Fintype F] [DecidableEq F] {E : Fin 14 ↪ F} {s : Fin 17 ↪ F}
    {D : Sites E s} {W R : Type}

structure Link (D : Sites E s) (W R : Type) where
  gate : Addr W → Prop
  V : Addr W → Addr W → R → R → Bool
  put : Addr W → R → D.Record
  get : Addr W → D.Record → R
  cost : Wire.Pair (Addr W) → Scalar D
  represent : ∀ i, ∃ g, Represents D (cost i) g
  mirror : ∀ x y u v, V x y u v = true → ∀ j,
    cost (x,y,j) (put x u) = cost (y,x,j) (put y v)
  separate : ∀ x y, x.1 ≠ y.1 → gate x → gate y → ∀ u v,
    V x y (get x u) (get y v) ≠ true → (Draw.uniform Weight).E
      (fun j => if cost (x,y,j) u = cost (y,x,j) v then 1 else 0) ≤ 0.0012058

namespace Link

def rank (x : Addr W) := Fintype.equivFin Color x.1

theorem orient (a : Addr W → Instrument D R)
    (ok : Addr W → Prop) (V : Addr W → Addr W → R → R → Bool)
    (symm : ∀ x y u v, V x y u v = true → V y x v u = true)
    (trim : Addr W → R → R)
    (h : ∀ x y, Nonempty (Dual (a x) (a y) (fun u v => V x y u v = true)
      (fun u v => ok x → ok y → V x y (trim x u) (trim y v) = true))) :
    ∃ L : Link D W R, L.V = V ∧ L.gate = ok := by
  let d := fun x y => Classical.choice (h x y)
  let c (i : Wire.Pair (Addr W)) : Scalar D :=
    if rank i.1 < rank i.2.1 then (d i.1 i.2.1).left i.2.2
    else if rank i.2.1 < rank i.1 then (d i.2.1 i.1).right i.2.2 else fun _ => 0
  have forward (x y) (e : rank x < rank y) (j) :
      c (x,y,j) = (d x y).left j ∧ c (y,x,j) = (d x y).right j := by
    simp only [c,if_pos e,if_neg (not_lt_of_ge e.le),and_self]
  have reverse (x y) (e : rank x = rank y) (j) :
      c (x,y,j) = fun _ => 0 := by simp [c,e]
  refine ⟨⟨ok,V,fun x => (a x).pack,fun x u => trim x ((a x).read u),c,?_,?_,?_⟩,rfl,rfl⟩
  · intro i
    unfold c
    split
    · exact (d _ _).a _
    · split
      · exact (d _ _).b _
      · exact constant D 0
  · intro x y u v e j
    rcases lt_trichotomy (rank x) (rank y) with f|f|f
    · rw [(forward x y f j).1,(forward x y f j).2]
      exact (d x y).yes u v e j
    · rw [reverse x y f,reverse y x f.symm]
    · rw [(forward y x f j).1,(forward y x f j).2]
      exact ((d y x).yes v u (symm _ _ _ _ e) j).symm
  · intro x y ne hx hy u v e
    rcases lt_or_gt_of_ne (show rank x ≠ rank y from
      fun h => ne ((Fintype.equivFin Color).injective h)) with b|b
    · simp only [c,if_pos b,if_neg (not_lt_of_ge b.le)]
      exact (d x y).miss u v (fun h => e (h hx hy))
    · simp only [c,if_pos b,if_neg (not_lt_of_ge b.le)]
      simpa only [eq_comm] using
        (d y x).miss v u (fun h => e (symm _ _ _ _ (h hy hx)))

end Link
end MIPStar.GapFormal.HalfGap.SumTest
end

/-! Seven-bit aliases for the six roles. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Tableau
open ScalePrice.Tableau (Role sum_role)
open Finset

abbrev Label := Fin 6 → ZMod 2

/-- Alice's roles with all third-row labels (sec:packed). -/
abbrev AKey := Role Label

/-- Bob's roles with one third-column label (sec:packed). -/
abbrev BKey := Role Unit

/-- Number of visible aliases assigned to each Alice role (sec:packed). -/
def countA : AKey → ℕ
  | .one => 8
  | .two => 18
  | .three _ => 1
  | .ask => 18
  | .mirror => 8
  | .ref _ => 4

/-- Number of visible aliases assigned to each Bob role (sec:packed). -/
def countB : BKey → ℕ
  | .one => 9
  | .two => 27
  | .three _ => 27
  | .ask => 32
  | .mirror => 15
  | .ref _ => 6

/-- Alice's full question including its alias (sec:packed). -/
abbrev Alice := Σ x, Fin (countA x)

/-- Bob's full question including its alias (sec:packed). -/
abbrev Bob := Σ y, Fin (countB y)

/-- Alice has exactly 128 questions (sec:packed). -/
lemma sizeA : Fintype.card Alice = 128 := by
  rw [Fintype.card_sigma,sum_role]
  norm_num [countA,Label,Fintype.card_fun,ZMod.card]

/-- Bob has exactly 128 questions (sec:packed). -/
lemma sizeB : Fintype.card Bob = 128 := by
  rw [Fintype.card_sigma,sum_role]
  simp [countB]

instance : Nonempty Alice := ⟨⟨.one,⟨0,by decide⟩⟩⟩

instance : Nonempty Bob := ⟨⟨.one,⟨0,by decide⟩⟩⟩

def across : Alice ≃ Bob := Fintype.equivOfCardEq (sizeA.trans sizeB.symm)

end MIPStar.GapFormal.HalfGap.Tableau
end

/-! Apply the discriminant test to the loss and its complement along one line. -/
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

lemma discr {u q r : ℝ} (h : ∀ t : ℝ, 0 ≤ u - 2*(t*r)+t^2*q) :
    r^2 ≤ u*q := by
  have p (t : ℝ) : 0 ≤ q*(t*t)+(-2*r)*t+u := by linarith only [h t]
  have z := discrim_le_zero p
  unfold discrim at z
  linarith only [z]

lemma angle {δ u q p z r : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hp : 0 ≤ p) (hz : 0 ≤ z)
    (hq : 0 ≤ q) (gap : δ*p ≤ u)
    (lo : ∀ t : ℝ, 0 ≤ u-2*(t*r)+t^2*q)
    (hi : ∀ t : ℝ, u-2*(t*r)+t^2*q ≤ p+t^2*z) :
    √u ≤ √(1-δ)*√z+√(u-2*r+q) := by
  have hu := (mul_nonneg hd hp).trans gap
  have h := sub_nonneg.mpr hd'
  rw [← sqrt_mul h]
  have step {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ (1-δ)*z) (b2 : b ≤ q)
      (br : r^2 ≤ u*b) : √u ≤ √((1-δ)*z)+√(u-2*r+q) := by
    have e : r ≤ √u*√b := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt hu,sq_sqrt b0]
      exact br
    have s : √u-√b ≤ √(u-2*r+q) := by
      apply le_sqrt_of_sq_le
      linarith only [e,b2,sq_sqrt hu,sq_sqrt b0]
    linarith only [s,sqrt_le_sqrt b1]
  rcases le_total q ((1-δ)*z) with a|a
  · exact step hq a le_rfl (discr lo)
  have d : p-u ≥ 0 := by linarith only [hi 0]
  have k : (-r)^2 ≤ (p-u)*(z-q) :=
    discr (fun t => by linarith only [hi t])
  apply step (mul_nonneg h hz) le_rfl a
  have m := mul_le_mul_of_nonneg_left (show z-q ≤ δ*z by linarith only [a]) d
  linarith only [k,m,mul_le_mul_of_nonneg_right gap hz]

end MIPStar.GapFormal.HalfGap.North
end

/-! Counting measure on the seed array. -/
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
variable {V ι : Type} [Fintype V] [Fintype ι]
open Image (sq_plus ip_add_l ip_add_r)

def mass (x : V → ι → ℂ) := ∑ i, N₂ (x i)

def dot (x y : V → ι → ℂ) := ∑ i, ip (x i) (y i)

def midpoint (x y : V → ι → ℂ) := (1/2:ℝ) • (x+y)
variable (x y z : V → ι → ℂ)

lemma mass_nn : 0 ≤ mass x := sum_nonneg fun _ _ => sq_nonnegative _

lemma sym : dot x y = dot y x := sum_congr rfl fun _ _ => ip_sym _ _

lemma self : dot x x = mass x := by simp only [dot,ip_self,mass]

lemma subtract : dot x (y-z) = dot x y - dot x z := by
  simp only [dot,Pi.sub_apply,ip_sub_r,sum_sub_distrib]

lemma mass_sub : mass (x-y) = mass x+mass y-2*dot x y := by
  simp only [mass,Pi.sub_apply,sq_sub,sum_sub_distrib,sum_add_distrib,← mul_sum,dot]

lemma mass_line (t : ℝ) : mass (x-t • y) = mass x - 2*(t*dot x y)+t^2*mass y := by
  rw [mass_sub]
  simp only [mass,dot,Pi.smul_apply,sq_scale,ip_smul_r,← mul_sum]
  ring

lemma middle : dot x y ≤ mass (midpoint x y) ∧
    mass (midpoint x y) ≤ (mass x+mass y)/2 := by
  have h := mass_nn (x-y)
  simp only [mass_sub] at h
  have e : mass (midpoint x y) = (1/2:ℝ)^2*(mass x+mass y+2*dot x y) := by
    simp only [mass,midpoint,Pi.smul_apply,sq_scale,Pi.add_apply,sq_plus,sum_add_distrib,
      ← mul_sum,dot]
  constructor <;> linarith only [e,h]

end MIPStar.GapFormal.HalfGap.North
end

/-! Projection onto the invariant arrays by averaging the translations. -/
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
variable {V ι : Type} [Fintype V] [Fintype ι] [AddCommGroup V] [DecidableEq ι]
    (B : V → Op ι)
    (law : ∀ i j, B i * B j = B (i+j)) (unit : ∀ i, (B i)ᴴ * B i = 1)
    (x y : V → ι → ℂ)

def applyShift (k : V) (r : V) := B k *ᵥ x (r+k)

def project (r : V) := (U V).mean fun k => applyShift B x k r

include law in
omit [DecidableEq ι] in
lemma fixed (k : V) : applyShift B (project B x) k = project B x := by
  ext1 r
  have l (j : V) : B k *ᵥ applyShift B x j (r+k) = applyShift B x (k+j) r := by
    rw [applyShift,applyShift,mulVec_mulVec,law,add_assoc]
  rw [applyShift]
  simp only [project,Draw.mean,mulVec_sum,mulVec_smul,
    Draw.uniform,l]
  exact Fintype.sum_equiv (Equiv.addLeft k) _ _ (fun _ => rfl)

include unit in
lemma shift_dot (k : V) :
    dot (applyShift B x k) (applyShift B y k) = dot x y := by
  unfold dot
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun r => ?_
  rw [applyShift,applyShift,ip_adj,mulVec_mulVec,unit,one_mulVec]
  rfl

include unit in
lemma shift_mass (k : V) : mass (applyShift B x k) = mass x := by
  rw [← self,shift_dot B unit,self]

omit [DecidableEq ι] in
lemma avg_right : dot x (project B y) = (U V).E fun k => dot x (applyShift B y k) := by
  simp only [project,dot,Draw.mean_ip,Draw.sum]

include unit in
lemma dot_fixed (h : ∀ k, applyShift B x k = x) : dot x (project B y) = dot x y := by
  rw [avg_right]
  have e (k : V) : dot x (applyShift B y k) = dot x y := by
    simpa only [h] using shift_dot B unit x y k
  simp only [e,Draw.const]

omit [DecidableEq ι] in
lemma avg_mid : project B (midpoint x y) = midpoint (project B x) (project B y) := by
  ext1 r
  simp only [midpoint,project,Draw.mean,applyShift,Pi.smul_apply,Pi.add_apply,mulVec_add,
    mulVec_smul,smul_add,Finset.smul_sum,smul_comm _ (1/2:ℝ),sum_add_distrib]

end MIPStar.GapFormal.HalfGap.North
end

/-! Bound lost mass and orthogonal displacement by the same half cost. -/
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
variable {V ι : Type} [Fintype V] [Fintype ι] [AddCommGroup V] [DecidableEq ι]
    (B : V → Op ι)
    (law : ∀ i j, B i * B j = B (i+j)) (unit : ∀ i, (B i)ᴴ * B i = 1)
    (x y : V → ι → ℂ)
include law unit

lemma projected_pair : dot (project B x) (project B y) = dot x (project B y) := by
  rw [sym,dot_fixed B unit _ x (fixed B law y),sym]

lemma projected_perp : dot (project B x) (project B x-x) = 0 := by
  rw [subtract,dot_fixed B unit _ x (fixed B law x),sub_self]

theorem invariant {a p : ℝ} (hx : mass x = p) (hy : mass y = p)
    (hcost : (U V).E (fun k => mass (x-applyShift B y k)) ≤ 2*a^2) :
    p-a^2 ≤ mass (project B (midpoint x y)) ∧
    mass (project B (midpoint x y)-midpoint x y) ≤ a^2 := by
  simp only [mass_sub,hx,shift_mass B unit,hy,Draw.sub,Draw.const,Draw.scale,
    ← avg_right] at hcost
  have h : p-a^2 ≤ dot x (project B y) := by linarith only [hcost]
  rw [← projected_pair B law unit] at h
  have m := h.trans (middle _ _).1
  rw [← avg_mid] at m
  refine ⟨m,?_⟩
  have q := (middle x y).2
  rw [hx,hy] at q
  rw [mass_sub,← dot_fixed B unit _ _ (fixed B law _),self]
  linarith only [q,m]

end MIPStar.GapFormal.HalfGap.North
end
