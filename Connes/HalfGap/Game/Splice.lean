import Connes.HalfGap.Base
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.Samples

/-! Fresh coordinates and the selector
point have the required independent uniform laws. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
open ScalePrice.Wire (exchange uniform_prod uniform_equiv)
variable [Fintype F]

def Protocol.data (F : Type) [Fintype F] [Nonempty F] :=
  (Draw.uniform (Path F)).product (Draw.uniform Index)

/-- Exchange the two suffixes at the selected stage (sec:sums). -/
def shuffle (j : Fin 16) (z : Path F × Path F) : Path F × Path F :=
  (fun i => if i < j then z.2 i else z.1 i,fun i => if i < j then z.1 i else z.2 i)

omit [Fintype F] [Field F] in
/-- Exchanging the suffixes is an involution (sec:sums). -/
lemma shuffle_inv (j : Fin 16) : Function.Involutive (shuffle (F:=F) j) := by
  intro z
  apply Prod.ext <;> funext i <;> by_cases h : i < j <;> simp [shuffle,h]

/-- Splicing a fresh suffix restores the full continuation law (sec:sums). -/
lemma merged (j : Fin 16) (v : Packet F → ℝ) :
    (Draw.uniform (Path F)).E (fun u => (Protocol.data F).E (fun z => v (join j u z))) =
    (Protocol.data F).E v := by
  have e := exchange (Function.Involutive.toPerm _ (shuffle_inv (F:=F) j))
    (fun z => (Draw.uniform Index).E fun b => v (z.2,b))
  simp only [Draw.const] at e
  simp only [Protocol.data,Draw.product_E]
  exact e

/-- Exchange a scalar with the specified coordinate of a challenge vector (sec:sums). -/
def turn (j : Fin 16) (z : F × Path F) : F × Path F :=
  (z.2 j,Function.update z.2 j z.1)

omit [Fintype F] [Field F] in
/-- Exchanging the current challenge twice restores the original sample (sec:sums). -/
lemma turn_inv (j : Fin 16) : Function.Involutive (turn (F:=F) j) := by
  intro z
  simp [turn,Function.update_idem]

/-- The challenge at a fixed coordinate is uniform (sec:sums). -/
lemma present (j : Fin 16) (v : F → ℝ) :
    (Draw.uniform (Path F)).E (fun z => v (z j)) = (Draw.uniform F).E v := by
  have e := exchange (Function.Involutive.toPerm _ (turn_inv (F:=F) j)) (fun z => v z.1)
  change (Draw.uniform F).E (fun _ => (Draw.uniform (Path F)).E fun z => v (z j)) =
    (Draw.uniform F).E fun x => (Draw.uniform (Path F)).E (fun _ => v x) at e
  simpa only [Draw.const] using e

theorem two (i j : Fin 16) (h : i ≠ j) (f : F → F → ℝ) :
    (Draw.uniform (Path F)).E (fun z => f (z i) (z j)) =
      (Draw.uniform F).E fun t => (Draw.uniform F).E (f t) := by
  have e := exchange (Function.Involutive.toPerm _ (turn_inv (F:=F) i))
    (fun z => f z.1 (z.2 j))
  change (Draw.uniform F).E (fun x => (Draw.uniform (Path F)).E
    fun z => f (z i) (Function.update z i x j)) =
    (Draw.uniform F).E (fun x => (Draw.uniform (Path F)).E (fun z => f x (z j))) at e
  simpa only [Function.update_of_ne h.symm,Draw.const,present] using e

theorem selector (f : Point F → ℝ) :
    (Draw.uniform (Path F)).E (fun z => (Draw.uniform F).E fun t => f (pointAt z t)) =
      (Draw.uniform (Point F)).E f := by
  let e : Path F × F ≃ Point F :=
    { toFun := fun p => pointAt p.1 p.2
      invFun := fun z => (Fin.tail z,z 0)
      left_inv := by intro p; simp [pointAt]
      right_inv := by
        intro z
        funext i
        induction i using Fin.cases <;> simp [pointAt,Fin.tail] }
  rw [← uniform_equiv e,uniform_prod]
  rfl
end MIPStar.GapFormal.HalfGap.Wire
end

/-! Shorten the two boundary claims with consecutive challenges. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
variable [Fintype F] [DecidableEq F]

namespace Protocol

def ρ : ℝ := 1/32768

def root : ℝ := 47/262144

def δ : ℝ := 47/262136

def χ : ℝ := 0.0043983

lemma constants : (1-ρ)*δ = root ∧ root ≤ δ ∧ 39/262144 + ρ = root := by
  norm_num [root,ρ,δ]
variable (e : Protocol X F) (j : Fin 16)

def incoming (z : Path F) (x : F) := e.project z j.castSucc x

def outgoing (z : Path F) (p : Report F) :=
  e.project z j.succ (evalAt (n:=39) (z j) p)

omit [DecidableEq F] in
lemma first_in (z : Path F) (x : F) :
    e.incoming 0 z x = .inl x := Boundary.start e.π z x

omit [DecidableEq F] in
lemma in_ne {t : Fin 16} (h : 0 < t.val) (z : Path F) (x : F) :
    e.incoming t z x = .inr (e.π (z t * x)) := by
  have w : 0 < t.castSucc.val ∧ t.castSucc.val < 16 := ⟨h,t.isLt⟩
  rw [incoming,project,Boundary.project,dif_pos w]
  rfl

omit [DecidableEq F] in
lemma out_end (z : Path F) (p : Report F) :
    e.outgoing (Fin.last 15) z p = .inl (evalAt (n:=39) (z (Fin.last 15)) p) :=
  Boundary.finish e.π z _

omit [DecidableEq F] in
lemma out_ne {t : Fin 16} (h : t.val+1 < 16) (z : Path F) (p : Report F) :
    e.outgoing t z p = .inr (e.π (z ⟨t.val+1,h⟩ * evalAt (n:=39) (z t) p)) := by
  have w : 0 < t.succ.val ∧ t.succ.val < 16 := ⟨Nat.zero_lt_succ _,h⟩
  rw [outgoing,project,Boundary.project,dif_pos w]
  rfl

theorem previous_collision (g : Boundary.Good e.π) :
    HS.Collision (Draw.uniform (Path F)) (e.incoming j) ρ := by
  intro x y h
  by_cases k : j.val = 0
  · have : j = 0 := Fin.ext k
    subst j
    simp [first_in,h,Draw.const,ρ]
  have a : 0 < j.val := by omega
  simp only [in_ne e a,Sum.inr.injEq]
  rw [present j (fun z => if e.π (z*x) = e.π (z*y) then 1 else 0)]
  exact g x y h

theorem next_collision (q : Fintype.card F = 2^18) (g : Boundary.Good e.π) :
    HS.Collision (Draw.uniform (Path F)) (e.outgoing j) root := by
  intro p r ne
  have m : (Draw.uniform F).E (fun z =>
      if evalAt (n:=39) z p = evalAt (n:=39) z r then 1 else 0) ≤ 39/262144 := by
    have w := ScalePrice.Wire.collision (F:=F) 39 p r ne
    simpa only [q,show (↑(2^18:ℕ):ℝ) = 262144 by norm_num,Nat.cast_ofNat] using w
  by_cases h : j.val+1 < 16
  · let i : Fin 16 := ⟨j.val+1,h⟩
    have d : j ≠ i := by simp [i,Fin.ext_iff]
    simp only [out_ne e h,Sum.inr.injEq]
    rw [two j i d (fun z u =>
      if e.π (u*evalAt (n:=39) z p) = e.π (u*evalAt (n:=39) z r) then 1 else 0)]
    refine le_trans ?_ ((add_le_add_left m ρ).trans_eq ?_)
    · rw [← (Draw.uniform F).const ρ,← Draw.add]
      apply Draw.mono
      intro z
      split
      · simp only [‹evalAt (n:=39) z p = evalAt (n:=39) z r›,if_true,Draw.const]
        norm_num [ρ]
      · simpa only [zero_add,add_zero] using g _ _ ‹_›
    · norm_num [root,ρ]
  · have : j = Fin.last 15 := Fin.ext (by simp; omega)
    subst j
    simp only [out_end,Sum.inl.injEq]
    rw [present _ (fun z => if evalAt (n:=39) z p = evalAt (n:=39) z r then 1 else 0)]
    exact m.trans (by norm_num [root])
end Protocol
end MIPStar.GapFormal.HalfGap.Wire
end

/-! The pair of true images at the chosen
stage depends only on its prefix and fresh suffix. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
variable [Fintype F] [DecidableEq F]

namespace Protocol
variable (e : Protocol X F) (j : Fin 16)

def whole (j : Fin 16) := HS.jointLabel (fun z => e.image z j) e.hash

lemma fresh (u : Path F) (z : Packet F) (p : Report F) :
    e.image (join j u z).1 j p = e.image z.1 j p := by
  rw [image,image,now]
  simp only [project,Boundary.project,join]
  apply Prod.ext
  · simp
  · simp only [Fin.val_succ]
    split
    · rename_i h
      have b : ¬ (⟨j.val+1,h.2⟩ : Fin 16) < j := Nat.not_lt_of_ge (Nat.le_succ _)
      rw [if_neg b]
    · rfl

lemma from_prefix (u : Path F) (z : Packet F) (i : Pair X) (a c : Reply F)
    (h : e.verify (full i (join j u z)) (short i j (past j u)) a c) :
    e.triple i (join j u z) j a = e.whole j z c.2.2.2 := by
  have t := e.compare_prefix (i:=i) (r:=join j u z) (j:=j) (a:=a) (c:=c)
    (by rwa [past_join])
  rw [fields,fresh] at t
  exact t
variable {e} {L : Type} (b : e.Ledger L)

lemma Ledger.agree (u : Path F) (z : Packet F) (i : Pair X) (l : L) :
    (b.truth i (join j u z) j.castSucc l,b.truth i (join j u z) j.succ l) =
      e.image z.1 j (b.reports i j (past j u) l) := by
  rw [b.adjacent,fresh,past_join]

end Protocol
end MIPStar.GapFormal.HalfGap.Wire
end

/-! costlinden.tex. Different comparisons and gaps on different sites. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {O I J X Y A B ι κ : Type}
  [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  {p : Draw I} {q : Draw J} {z : O → I → X} {w : O → J → Y}
  {G : O → Game X Y A B}
variable [Fintype O] [DecidableEq X] [DecidableEq Y] [DecidableEq ι] [DecidableEq κ]
  {h : Letters p z} {k : Letters q w} {S : I → Op ι} {T : J → Op κ}
  {e : O → I → A → Op ι} {f : O → J → B → Op κ}
  (L : Letters.Lifted h S e) (R : Letters.Lifted k T f) (v : ι × κ → ℂ)
  {δ : O → ℝ} {r : ℝ}

/-- Use the same variance budget across selected sites of either orientation. -/
theorem positions [Nonempty A] [Nonempty B]
    (g : ∀ a, Free (G a)) (ht : ∀ a, (G a).total ≠ 0)
    (hq : ∀ a, (G a).qValue ≤ 1-δ a) (hd : ∀ a, 0 ≤ δ a)
    (hr : 0 < r) (hu : r ≤ 1)
    (h : Letters p z) (k : Letters q w)
    (s : ∀ i, 0 ≤ S i) (t : ∀ j, 0 ≤ T j)
    (s' : ∀ i, S i ≤ 1) (t' : ∀ j, T j ≤ 1)
    (ep : ∀ a i b, 0 ≤ e a i b) (fp : ∀ a j c, 0 ≤ f a j c)
    (et : ∀ a i, ∑ b, e a i b = S i) (ft : ∀ a j, ∑ c, f a j c = T j) :
    (r*(1-r)*(∑ a, δ a)) * pair v (mix p.w S) (mix q.w T) -
      (1-r)*(∑ a, bad (G a) p q z w v e f a) ≤
    r*((pair v 1 (mix q.w T) - pair v (mix p.w S) (mix q.w T)) +
      (pair v (mix p.w S) 1 - pair v (mix p.w S) (mix q.w T))) := by
  obtain ⟨l⟩ := h.lift S e s s' ep et
  obtain ⟨m⟩ := k.lift T f t t' fp ft
  have b := sum_le_sum (s := univ) fun a _ => branch l m v (g a) (ht a) (hq a) (hd a) hr hu a
  rw [sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    sum_add_distrib,← pair_sum_l,← pair_sum_r] at b
  refine b.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hr.le)
  · rw [← pair_sub_l]
    exact pair_le_l v l.change (mix_nn q.pos T t)
  · rw [← pair_sub_r]
    exact pair_le_r v (mix_nn p.pos S s) m.change

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. Only outcomes with a reported record enter the sum. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- Positive effects for the reported outcomes. The missing mass is abstention. -/
structure Report (U ι : Type) [Fintype U] [Fintype ι] [DecidableEq ι] where
  E : U → Op ι
  pos : ∀ u, 0 ≤ E u
  bound : ∑ u, E u ≤ 1
variable {O I J X Y A B U V K ι κ : Type}
  [Fintype I] [Fintype J] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype U] [Fintype V] [Fintype K] [DecidableEq K]
  (p : Draw I) (q : Draw J) (v : ι × κ → ℂ) (P : I → Report U ι) (Q : J → Report V κ)
  (s : U → K) (t : V → K)

/-- Effect for a common summary at an address. -/
def coarse (k : K) (i : I) := group (P i).E s k

omit [Fintype I] [Fintype K] in
/-- Each exposed tag effect is positive. -/
lemma pos (k : K) (i : I) : 0 ≤ coarse P s k i :=
  group_pos (fun u => (P i).pos u) _ _

omit [Fintype I] in
/-- The tags partition the reported mass. -/
lemma total (i : I) : ∑ k, coarse P s k i = ∑ u, (P i).E u :=
  group_sum _ _

omit [Fintype I] in
/-- Each tag effect is bounded by the identity. -/
lemma below (k : K) (i : I) : coarse P s k i ≤ 1 :=
  (single_le_sum (f := fun l => coarse P s l i) (fun l _ => pos P s l i)
    (mem_univ k)).trans ((total P s i).trans_le (P i).bound)

/-- Mean total mass of the reported tags. -/
lemma mean_total : 
    ∑ k, mix p.w (coarse P s k) = mix p.w (fun i => ∑ u, (P i).E u) := by
  rw [mix_sum]
  simp only [total]

/-- Pairing against an independently chosen pair of addresses. -/
def prob (f : I → J → U → V → ℝ) :=
  p.E fun i => q.E fun j => ∑ u, ∑ b, f i j u b * pair v ((P i).E u) ((Q j).E b)

/-- Pair the matching tag means to compute the probability of passing. -/
lemma pass :
    (∑ k, pair v (mix p.w (coarse P s k)) (mix q.w (coarse Q t k))) =
      prob p q v P Q fun _ _ u b => if s u = t b then 1 else 0 := by
  have e (S : I → Op ι) (T : J → Op κ) : pair v (mix p.w S) (mix q.w T) =
      p.E fun i => q.E fun j => pair v (S i) (T j) := by
    rw [pair_mix_l]
    simp only [Draw.E,pair_mix_r]
  simp_rw [e]
  simp only [prob,coarse,ite_mul,one_mul,zero_mul]
  simp only [← Draw.sum,group_match]
variable [Fintype A] [DecidableEq A] (f : O → U → A)

/-- Refine the same summary by the fresh answer. -/
def part (k : K) (a : O) (i : I) (b : A) :=
  group (P i).E (fun u => (s u,f a u)) (k,b)

omit [Fintype I] [Fintype K] in
omit [Fintype A] in
/-- Each refined answer effect is positive. -/
lemma part_pos (k : K) (a : O) (i : I) (b : A) : 0 ≤ part P s f k a i b :=
  group_pos (fun u => (P i).pos u) _ _

omit [Fintype I] [Fintype K] in
/-- Summing the refined answers recovers their tag effect. -/
lemma part_total (k : K) (a : O) (i : I) : (∑ b, part P s f k a i b) = coarse P s k i :=
  group_refine _ _ (f a) _

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. Sum over common reported tags. Drop abstentions on both sides. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {O I J X Y A B U V K ι κ : Type}
  [Fintype I] [Fintype J] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype U] [Fintype V] [Fintype K] [DecidableEq K]
  {p : Draw I} {q : Draw J} (v : ι × κ → ℂ) (P : I → Report U ι) (Q : J → Report V κ)
  (s : U → K) (t : V → K)
variable [Fintype O] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (f : O → U → A) (l : O → V → B) {G : O → Game X Y A B}
  {z : O → I → X} {w : O → J → Y}

/-- Count of failures, used only on the pass event. -/
def failures (G : O → Game X Y A B) (z : O → I → X) (w : O → J → Y)
    (f : O → U → A) (l : O → V → B) (i : I) (j : J) (u : U) (b : V) :=
  ∑ a, if (G a).V (z a i) (w a j) (f a u) (l a b) then (0:ℝ) else 1

/-- Sum the conditional failure charges over exposed tags and uninspected positions. -/
lemma sum_bad :
    (∑ k, ∑ a, bad (G a) p q z w v (part P s f k) (part Q t l k) a) =
    prob p q v P Q (fun i j u b => if s u = t b then failures G z w f l i j u b else 0) := by
  rw [sum_comm]
  simp only [bad,← Draw.sum,part,reject_group,prob]
  refine p.cong fun i => q.cong fun j => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases e : s u = t b
  · simp only [if_pos e,failures,Finset.sum_mul,ite_mul,zero_mul,one_mul]
  · simp [e]
variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
  [DecidableEq X] [DecidableEq Y] {δ : O → ℝ} {r : ℝ}

/-- The conditional flag bound, in terms of the original joint answer distribution. -/
theorem flags (g : ∀ a, Free (G a)) (ht : ∀ a, (G a).total ≠ 0)
    (hq : ∀ a, (G a).qValue ≤ 1-δ a)
    (hd : ∀ a, 0 ≤ δ a) (hr : 0 < r) (hu : r ≤ 1)
    (h : Letters p z) (k : Letters q w) :
    let b := prob p q v P Q (fun _ _ u b => if s u = t b then 1 else 0)
    let d := prob p q v P Q (fun i j u b => if s u = t b then failures G z w f l i j u b else 0)
    let a := pair v (mix p.w fun i => ∑ u, (P i).E u) 1
    let c := pair v 1 (mix q.w fun j => ∑ w, (Q j).E w)
    (r*(1-r)*(∑ o, δ o))*b - (1-r)*d ≤ r*(a+c-2*b) := by
  have e := sum_le_sum (s := univ) fun a _ =>
    positions v g ht hq hd hr hu h k (pos P s a) (pos Q t a) (below P s a) (below Q t a)
      (part_pos P s f a) (part_pos Q t l a) (part_total P s f a) (part_total Q t l a)
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,
    sum_sub_distrib,sum_sub_distrib,← pair_sum_r,← pair_sum_l,mean_total,mean_total,
    pass,sum_bad] at e
  exact e.trans_eq (by ring)

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. The unnormalized strategy after dropping local failures. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {D T O H X Y A B I J L R : Type}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype A] [Fintype B]
  {G : D → Game X Y A B} {x : I → D → X} {y : J → D → Y}

/-- The two submeasurements need not be completed, even on the rejected sites. -/
structure Play (I J D A B ι κ : Type) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype D] [DecidableEq D]
    [Fintype A] [Fintype B] where
  ψ : ι × κ → ℂ
  alice : I → Report (D → A) ι
  bob : J → Report (D → B) κ
variable (S : Play I J D A B ι κ)
local notation "UI" => Draw.uniform I
local notation "UJ" => Draw.uniform J

/-- Use a different local test at each site. Unselected sites pass automatically. -/
def pattern (G : D → Game X Y A B) (x : I → D → X) (y : J → D → Y)
    (i : I) (j : J) (a : D → A) (b : D → B) (d : D) :=
  (G d).V (x i d) (y j d) (a d) (b d)

/-- Integrate over reported outcomes on both sides. -/
def sample (G : D → Game X Y A B) (x : I → D → X) (y : J → D → Y)
    (f : (D → Bool) → ℝ) :=
  prob UI UJ S.ψ S.alice S.bob fun i j a b => f (pattern G x y i j a b)

/-- The one-sided mass before testing the pair. -/
def sA := (UI).E fun i => pair S.ψ (∑ u, (S.alice i).E u) 1

/-- The second one-sided mass before testing the pair. -/
def sB := (UJ).E fun j => pair S.ψ 1 (∑ w, (S.bob j).E w)

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
/-- Positivity holds with the same vector across the submeasurements. -/
lemma corr_pos (i : I) (j : J) (u : D → A) (w : D → B) :
    0 ≤ pair S.ψ ((S.alice i).E u) ((S.bob j).E w) :=
  pair_nn _ ((S.alice i).pos _) ((S.bob j).pos _)

/-- Monotonicity of the restricted expectation. -/
lemma mono {f g : (D → Bool) → ℝ} (h : ∀ b, f b ≤ g b) :
    sample S G x y f ≤ sample S G x y g :=
  (UI).mono fun i => (UJ).mono fun j => sum_le_sum fun u _ => sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_right (h _) (corr_pos S i j u w)

/-- Nonnegative payoffs have nonnegative restricted expectation. -/
lemma nonneg {f : (D → Bool) → ℝ} (h : ∀ b, 0 ≤ f b) :
    0 ≤ sample S G x y f := by
  have e := mono (G:=G) (x:=x) (y:=y) (f:=fun _ => 0) S h
  simpa only [sample,prob,zero_mul,sum_const_zero,Draw.const] using e

/-- Interchange averaging over screens with averaging over play. -/
lemma avg_sample [Fintype H] (p : Draw H) (f : H → (D → Bool) → ℝ) :
    p.E (fun h => sample S G x y (f h)) = sample S G x y (fun b => p.E fun h => f h b) := by
  unfold sample prob
  rw [p.flip]
  refine (UI).cong fun i => ?_
  rw [p.flip]
  simp only [Draw.sum,Draw.scale']

/-- A complement within the joint reported mass charges only its own failures. -/
lemma charge (c : ℝ) (f : (D → Bool) → ℝ) :
    sample S G x y (fun b => c*(1-f b)) ≤
      c*(sample S G x y (fun _ => 1)-sample S G x y f) := by
  simp only [sample,prob,mul_assoc,sub_mul,one_mul,← Finset.mul_sum,sum_sub_distrib,
    Draw.scale,Draw.sub,le_refl]

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. Condition on the words on the chosen hyperplane. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {D T O H X Y A B I J L R : Type}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype A] [Fintype B]
  {G : D → Game X Y A B} {x : I → D → X} {y : J → D → Y}
variable (S : Play I J D A B ι κ)
local notation "UI" => Draw.uniform I
local notation "UJ" => Draw.uniform J
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype L] [Fintype R]
  {s : T → D} {u : O → D}
  (a : Refill s u x L) (b : Refill s u y R)

/-- Refilling a pair of addresses in the restricted strategy. -/
def fiber (G : D → Game X Y A B) (i : I) (j : J) (f : (D → Bool) → ℝ) :=
  prob a.p b.p S.ψ (fun l => S.alice (a.go i l)) (fun r => S.bob (b.go j r))
    (fun l r v w => f (pattern G x y (a.go i l) (b.go j r) v w))

/-- Recover the original strategy, including both local abstention rules. -/
lemma restore_play (f : (D → Bool) → ℝ) :
    (UI).E (fun i => (UJ).E fun j => fiber S a b G i j f) = sample S G x y f :=
  steady a b (fun i j => ∑ v, ∑ w, f (pattern G x y i j v w) *
    pair S.ψ ((S.alice i).E v) ((S.bob j).E w))
variable [Fintype O] [Fintype T] [Nonempty A] [Nonempty B] {δ : D → ℝ} {r : ℝ}

/-- Use a dependent family of summary alphabets on the exposed positions. -/
theorem fiber_charge (g : ∀ d, Free (G d)) (cmp : ∀ d, Comparison (G d))
    (ht : ∀ d, (G d).total ≠ 0) (hq : ∀ d, (G d).qValue ≤ 1-δ d)
    (hd : ∀ d, 0 ≤ δ d) (hr : 0 < r) (hu : r ≤ 1) (i : I) (j : J) :
    r*(1-r)*(∑ o, δ (u o)) * fiber S a b G i j (hit s) -
      (1-r)*fiber S a b G i j (fun m => hit s m * count u m) ≤
    r*(a.p.E (fun l => pair S.ψ (∑ v, (S.alice (a.go i l)).E v) 1) +
       b.p.E (fun k => pair S.ψ 1 (∑ w, (S.bob (b.go j k)).E w)) -
       2*fiber S a b G i j (hit s)) := by
  unfold Comparison at cmp
  choose K fk d e c using cmp
  letI := fk
  let m := fun v : D → A => fun t => d (s t) (x i (s t)) (y j (s t)) (v (s t))
  let n := fun w : D → B => fun t => e (s t) (x i (s t)) (y j (s t)) (w (s t))
  have ok (l : L) (k : R) (v : D → A) (w : D → B) :
      hit s (pattern G x y (a.go i l) (b.go j k) v w) =
        if m v = n w then 1 else 0 := by
    simp only [hit,pattern,c,a.fixed,b.fixed,m,n,funext_iff]
  have z := flags (G:=fun o => G (u o)) (δ:=fun o => δ (u o))
    S.ψ (fun l => S.alice (a.go i l)) (fun k => S.bob (b.go j k)) m n
    (fun o v => v (u o)) (fun o w => w (u o)) (fun o => g _) (fun o => ht _)
    (fun o => hq _) (fun o => hd _) hr hu (a.fresh i) (b.fresh j)
  simp only [fiber,ok,ite_mul,one_mul,zero_mul]
  simp only [pair_mix_l,pair_mix_r] at z
  exact z

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. Integrate the plane charge with abstentions. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {D T O H X Y A B I J L R : Type}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype A] [Fintype B]
  {G : D → Game X Y A B} {x : I → D → X} {y : J → D → Y}
variable (S : Play I J D A B ι κ)
local notation "UI" => Draw.uniform I
local notation "UJ" => Draw.uniform J
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype L] [Fintype R]
  {s : T → D} {u : O → D}
  (a : Refill s u x L) (b : Refill s u y R)
variable [Fintype O] [Fintype T] [Nonempty A] [Nonempty B] {δ : D → ℝ} {r : ℝ}

include a b in
/-- The marginal terms are independent of the plane after refilling. -/
theorem conditional (g : ∀ d, Free (G d)) (cmp : ∀ d, Comparison (G d))
    (ht : ∀ d, (G d).total ≠ 0) (hq : ∀ d, (G d).qValue ≤ 1-δ d)
    (hd : ∀ d, 0 ≤ δ d) (hr : 0 < r) (hu : r ≤ 1) :
    r*(1-r)*(∑ o, δ (u o)) * sample S G x y (hit s) -
      (1-r)*sample S G x y (fun m => hit s m * count u m) ≤
    r*(sA S+sB S-2*sample S G x y (hit s)) := by
  have e := (UI).mono fun i => (UJ).mono fun j =>
    fiber_charge S a b g cmp ht hq hd hr hu i j
  have l := a.steady (fun i => pair S.ψ (∑ u, (S.alice i).E u) 1)
  have k := b.steady (fun j => pair S.ψ 1 (∑ w, (S.bob j).E w))
  simp only [Draw.sub,Draw.add,Draw.scale,Draw.const,restore_play,l,k] at e
  exact e
variable [Fintype H] {c : ℝ} (W : GapFormal.Power.Screen H D T O c)

omit [Fintype T] [Nonempty A] [Nonempty B] in
omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
/-- Count all failures outside the plane, including zero charges on unselected sites. -/
lemma incident :
    W.μ.E (fun i => sample S G x y (fun m => hit (W.see i) m * count (W.rest i) m)) ≤
    c*(sample S G x y (fun _ => 1)-W.μ.E (fun i => sample S G x y (hit (W.see i)))) := by
  rw [avg_sample,avg_sample]
  exact (mono S W.bound).trans (charge S c _)

/-- A common lower bound on the sum of gaps across the unexposed positions suffices. -/
theorem averaged (a : ∀ h, Refill (W.see h) (W.rest h) x L)
    (b : ∀ h, Refill (W.see h) (W.rest h) y R)
    (g : ∀ d, Free (G d)) (cmp : ∀ d, Comparison (G d))
    (ht : ∀ d, (G d).total ≠ 0) (hq : ∀ d, (G d).qValue ≤ 1-δ d)
    (hd : ∀ d, 0 ≤ δ d) (hr : 0 < r) (hu : r ≤ 1)
    {t : ℝ} (htot : ∀ h, t ≤ ∑ o, δ (W.rest h o)) :
    let P := W.μ.E (fun i => sample S G x y (hit (W.see i)))
    r*(1-r)*t * P ≤ (1-r)*c*(sample S G x y (fun _ => 1)-P) + r*(sA S+sB S-2*P) := by
  have step (i : H) :
      r*(1-r)*t * sample S G x y (hit (W.see i)) -
        (1-r)*sample S G x y (fun m => hit (W.see i) m * count (W.rest i) m) ≤
      r*(sA S+sB S-2*sample S G x y (hit (W.see i))) := by
    refine le_trans ?_ (conditional S (a i) (b i) g cmp ht hq hd hr hu)
    refine sub_le_sub ?_ le_rfl
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htot i) (mul_nonneg hr.le (sub_nonneg.mpr hu)))
      (nonneg S fun m => by unfold hit; split <;> norm_num))
  have e := W.μ.mono step
  rw [Draw.sub,Draw.scale,Draw.scale,Draw.scale,Draw.sub,Draw.const,Draw.scale] at e
  have l := mul_le_mul_of_nonneg_left (incident (G:=G) (x:=x) (y:=y) S W)
    (sub_nonneg.mpr hu)
  dsimp only
  linarith only [l,e]

end MIPStar.GapFormal.HalfGap
end
