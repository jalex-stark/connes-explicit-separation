import Connes.GapFormal.CurveStep
import Connes.GapFormal.SlotLower
import Connes.GapFormal.Schedules

/-! costfirst.tex. Last iterate and the exponential cutoff. -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.First.RateCert
open Connes.Dinur
set_option maxHeartbeats 3200000
set_option maxRecDepth 80000

/-- Final integer for N = 65536, including the constant tail (sec:intermediate). -/
theorem iterate {X d : ℕ → ℝ} (h : Rate.Bounds 2048 217 65536 X d)
    (m : Monotone X) (start : (Block.M:ℝ) ≤ X 1) :
    (341546361752:ℝ)/100 ≤ X 65536 := by
  have v := GapFormal.RateCert.bound h m start 33200 12000476 3415463617520
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at v
  linarith only [v]

open Real Finset

/-- The reported strict gap, via a rational lower sum for the exponential (sec:intermediate). -/
theorem cutoff : exp (-(1/14500 * (341546361752/100) / 1000000)) <
    1-20986/100000 := by
  have h := sum_le_exp_of_nonneg (x:=1/14500 * (341546361752/100) / 1000000)
    (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at h
  rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  norm_num
  linarith only [h]

end MIPStar.GapFormal.ScalePrice.First.RateCert

/-! costfirst.tex and costpacked.tex. A projective loss bound covers every finite POVM. -/
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform

section
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix
open scoped Kronecker

variable {X Y : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]

/-- Extend a uniform projective loss bound to finite-dimensional value by dilation
(sec:intermediate). -/
theorem pvm_bound (G : Game X Y A B) (ht : G.total ≠ 0) {δ : ℝ} (hv : 0 ≤ 1-δ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (u : ι × κ → ℂ) (M : X → Projectors A ι) (N : Y → Projectors B κ),
      δ*BridgeJoin.sq u ≤ GapFormal.loss G M N u) :
    G.qValue ≤ 1-δ := by
  apply Game.qValue_le _ hv
  intro ι κ _ _ _ _ S
  obtain ⟨l⟩ := BridgePVM.dilation A ι ι
  obtain ⟨r⟩ := BridgePVM.dilation B κ κ
  choose M hm using fun x => Enlarge.realize l (S.alice x)
  choose N hn using fun y => Enlarge.realize r (S.bob y)
  let u := (l.W ⊗ₖ r.W) *ᵥ S.ψ
  have v : BridgeJoin.sq u = 1 := by
    have a := congrArg Complex.re S.norm_ψ
    rw [dot_sq,Complex.ofReal_re,Complex.one_re] at a
    rw [← pair_one,pair_factor,Matrix.mul_one,Matrix.mul_one,l.iso,r.iso,pair_one]
    exact a
  have c (x y i j) : BridgeJoin.pair u ((M x).E i) ((N y).E j) = S.corr x y i j := by
    rw [pair_factor,hm x i,hn y j]
    rfl
  have k : GapFormal.loss G M N u = 1-G.winProb S.corr := by
    unfold GapFormal.loss avg reject
    simp only [complement,v,mul_sub,mul_one,sum_sub_distrib,
      G.sum_μ ht,Game.winProb]
    simp only [event,c]
  have a := h u M N
  rw [v,k] at a
  linarith only [a]

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)

/-- The first comparison before repetition, with its full unnormalised question weights
(sec:intermediate). -/
theorem finite (q : Fintype.card F = 2^18) : (game r e c d).qValue ≤ 1-1/14500 :=
  pvm_bound _ (by rw [total]; norm_num) (by norm_num)
    (fun u M N => lower r e c d u M N q)

end

/-! A private pass reduces the second moment of the conditional mean (sec:intermediate). -/
section
open Real

variable [Fintype A] (μ : Draw A) (f g : A → ℝ)

/-- Cauchy–Schwarz for the absolute scalar pairing. -/
lemma scalar_cs :
    |μ.E (fun a => f a*g a)| ≤ √(μ.E fun a => (f a)^2)*√(μ.E fun a => (g a)^2) := by
  have k : |μ.E (fun a => f a*g a)| ≤ μ.E (fun a => |f a*g a|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (μ.pos _),Draw.E,le_refl]
  refine k.trans (μ.cs (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_)
  intro x
  rw [sqrt_sq_eq_abs,sqrt_sq_eq_abs,abs_mul]

/-- Centering at the mean minimizes expected squared distance. -/
lemma cc (h : μ.E f = 0) (x : ℝ) :
    μ.E (fun i => (f i)^2) ≤ μ.E fun i => (f i-x)^2 := by
  simp only [sub_sq,Draw.add,Draw.sub,Draw.scale',Draw.scale,h,Draw.const]
  linarith only [sq_nonneg x]

/-- Control the shared component of a mean using a private branch. -/
lemma private_pass (k : A → ℝ) (p : ℝ) (h : μ.E (fun i => (g i)^2) = p)
    (w : ∀ i, g i*f i = f i-k i) :
    (μ.E f-μ.E k)^2 ≤ p*μ.E fun i => (f i)^2 := by
  have a := pow_le_pow_left₀ (abs_nonneg _) (scalar_cs μ g f) 2
  rw [← h]
  simpa only [sq_abs,w,Draw.sub,mul_pow,sq_sqrt (μ.nn (fun _ => sq_nonneg _))] using a

end

/-! The pass outputs carry no shared information (sec:intermediate). -/
section
local notation "SharedLaw" => (U (Shared F))
local notation "Personal" => (U (Private F))

variable (d : Control F) (f g : Prompt F → ℝ)

/-- Indicator of the pilots that use shared information. -/
def mask (v : Private F) : ℝ := if play d v.1 = .skip then 0 else 1
/-- Contribution of a skipped pilot to a question observable. -/
def cost (v : Private F) : ℝ := if play d v.1 = .skip then f (showTo d 0 v) else 0
/-- Mean question observable conditional on the shared seed. -/
def conditional (s : Shared F) := (Personal).E fun v => f (showTo d s v)

/-- The mean square mask equals the probability of an active pilot. -/
lemma mask_E : (Personal).E (fun v => (mask d v)^2) = 1-passRate := by
  rw [Wire.uniform_prod]
  dsimp only [mask]
  simp only [Draw.const,pilots d,lot_E,play_cast]
  have k (j : Step) : Mode.prior j ≠ .skip := by intro h; cases h
  simp only [if_neg (by decide : Mode.line ≠ .skip),if_neg (by decide : Mode.full ≠ .skip),
    if_neg (k _),Draw.const]
  norm_num [lineRate,fullRate,prefixRate,passRate]

omit [Fintype F] in
/-- Remove the private skipped contribution to isolate the active part. -/
lemma variable_part (s : Shared F) (v : Private F) :
    mask d v*f (showTo d s v) = f (showTo d s v)-cost d f v := by
  by_cases k : play d v.1 = .skip
  · simp [mask,cost,showTo,k,flag,cover]
  simp [mask,cost,k]

/-- The private branch contracts the second moment of a centered conditional mean. -/
theorem contract (h : (SharedLaw).E (conditional d f) = 0) :
    (SharedLaw).E (fun s => (conditional d f s)^2) ≤
    (1-passRate)*(SharedLaw).E (conditional d (fun x => (f x)^2)) := by
  refine (cc _ _ h ((Personal).E (cost d f))).trans ?_
  rw [← Draw.scale]
  exact Draw.mono _ fun s => private_pass _ (fun v => f (showTo d s v))
    (mask d) (cost d f) _ (mask_E d) (variable_part d f s)

end

/-! Maximal correlation from the two conditional expectations (sec:intermediate). -/
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)

section
variable (d : Control F)
open Real
local notation "SharedLaw" => (U (Shared F))
local notation "Personal" => (U (Private F))

variable (f g : Prompt F → ℝ)
local notation "G₁" => (game r e c d)

/-- Compute the first question mean from the common seed. -/
lemma left_mean :
    avg G₁ (fun x _ => f x) = (SharedLaw).E (conditional d f) := by
  rw [draw,Wire.uniform_prod]
  simp only [Wire.uniform_prod (X:=Private F) (Y:=Private F),ask,take,
    Bool.false_eq_true,ite_false,Draw.const]
  rfl

/-- Compute the second question mean from the common seed. -/
lemma right_mean :
    avg G₁ (fun _ y => g y) = (SharedLaw).E (conditional d g) := by
  rw [draw,Wire.uniform_prod]
  simp only [Wire.uniform_prod (X:=Private F) (Y:=Private F),ask,take,
    ite_true,Draw.const]
  rfl

/-- Conditional independence factors the product given the common seed. -/
lemma both_mean :
    avg G₁ (fun x y => f x*g y) =
      (SharedLaw).E (fun s => conditional d f s*conditional d g s) := by
  rw [draw,Wire.uniform_prod]
  refine Draw.cong _ fun s => ?_
  rw [Wire.uniform_prod]
  simp only [ask,take,Bool.false_eq_true,ite_true,ite_false,Draw.scale,Draw.scale',
    conditional]

/-- The correlation parameter is bounded by the active pilot probability. -/
theorem correlation : Correlation G₁ (1-passRate) := by
  intro f g a b
  rw [left_mean] at a
  rw [right_mean] at b
  rw [both_mean,left_mean r e c d (fun x => (f x)^2),
    right_mean r e c d (fun y => (g y)^2)]
  have k := (scalar_cs (SharedLaw) (conditional d f) (conditional d g)).trans
    (mul_le_mul (sqrt_le_sqrt (contract d f a)) (sqrt_le_sqrt (contract d g b))
      (sqrt_nonneg _) (sqrt_nonneg _))
  have w : 0 ≤ 1-passRate := by norm_num [passRate]
  rw [sqrt_mul w,sqrt_mul w,mul_mul_mul_comm,mul_self_sqrt w,← mul_assoc] at k
  exact k

end

/-! Local line, prefix and transcript readouts from an old record (sec:intermediate). -/
section
open SumTest (Degree)

/-- Reply on a visible line. -/
def restriction (l : Lines F) (a : Record F) : Answer F :=
  (Degree.letters (legal r e a l.2 l.1)).choose

omit [Fintype F] in
/-- The honest restricted answer evaluates to the label at the common point. -/
lemma at_through (z : V F) (v : Bearing F) (a : Record F) :
    readAt v.2 (restriction r e (through z v) a) =
      read (some (encode r e a)) z := by
  have h := (Degree.letters (legal r e a v.1 (z-v.2 • v.1))).choose_spec v.2
  refine h.trans ?_
  rw [Wide.shift,sub_add_cancel]
  simp only [read,label,Option.getD,encode]

/-- Payload computed from an honestly encoded record. -/
def honestH (t : Bool) (p : First.Pair F) (w : Weight F) (a : Record F) :=
  polyH r e c t p w (some (encode r e a))

/-- Fix just one coefficient list per prefix, without looking at the suffix or the key. -/
def prefixReply (t : Bool) (p : First.Pair F) (w : Weight F) (a : Record F)
    (j : Step) (x : Past F j) : Report F :=
  (reportable r.sym j (honestH r e c t p w a) x (small r e c t p w a)).choose

/-- The full pilot gives the 154 claims and the hashes of the 153 prefix answers. -/
def script (t : Bool) (z : Geo F) (a : Record F) : Chain F :=
  (claims r.sym (honestH r e c t z.1 z.2.1 a) z.2.2.1,fun j =>
    Power.linear z.2.2.2 (prefixReply r e c t z.1 z.2.1 a j (past j z.2.2.1)))

/-- An honest prefix report supplies the transcript triple at each stage. -/
lemma correct (t : Bool) (z : Geo F) (a : Record F) (j : Step) :
    triple j (script r e c t z a) = supply r.sym (z.2.2.1 j) z.2.2.2
      (prefixReply r e c t z.1 z.2.1 a j (past j z.2.2.1)) := by
  have h := (reportable r.sym j (honestH r e c t z.1 z.2.1 a)
    (past j z.2.2.1) (small r e c t z.1 z.2.1 a)).choose_spec
  simp only [script,triple,supply,Stage.checksum,prefixReply,h,Stage.prior,Stage.current]

/-- The initial transcript claim is the full weighted grid sum. -/
lemma start (t : Bool) (z : Geo F) (a : Record F) :
    Arc.init (script r e c t z a) = First.total r e c t z.1 (some (encode r e a)) z.2.1 :=
  by
    simp only [script,Arc.init,initial,First.total,honestH]
    refine sum_congr rfl fun u _ => ?_
    rw [show Stage.grid r.sym u = First.grid r u from rfl]

/-- The terminal transcript claim is the honest payload evaluation. -/
lemma finish (t : Bool) (z : Geo F) (a : Record F) :
    Arc.last (script r e c t z a) =
    payload r e c t z.1 z.2.1 z.2.2.1 (read (some (encode r e a)) z.2.2.1) :=
  terminal r.sym (honestH r e c t z.1 z.2.1 a) z.2.2.1

end

/-! The honest pilot uses only the visible typed address (sec:intermediate). -/
section
variable (d : Control F)

/-- An old address paired with its role bit. -/
abbrev Typed (F : Type) := Bool × Addr F

/-- Select the old role from the visible mode and flag. -/
def side (i t : Bool) : Mode → Bool
  | .line => t
  | .full => facing i t
  | .prior _ => facing (!i) t
  | .skip => t

/-- Obtain the typed address from one visible prompt. -/
def query (i : Bool) (v : Prompt F) : Typed F :=
  let t := side i (tag d v) (mode d v)
  (t,key t (word v).1)

/-- Compute a physical response locally from an old record. -/
def localReply (i : Bool) (v : Prompt F) (a : Record F) : Answer F :=
  let t := (query d i v).1
  let z := word v
  match mode d v with
  | .line => restriction r e (atLine v) a
  | .full => store (script r e c t z a)
  | .prior j => short (prefixReply r e c t z.1 z.2.1 a j (past j z.2.2.1))
  | .skip => 0

/-- Determine the local role from the active shared flags. -/
def role (i t o : Bool) (m : Mode) := side i (if m = .line then t else o) m

/-- Pair the chosen role with its corresponding shared address. -/
def place (z : Geo F) (t : Bool) : Typed F := (t,key t z.1)

/-- Express the honest answer directly in terms of the shared data and private line. -/
def jointReply (i _t o : Bool) (z : Geo F) (v : Bearing F) (a : Record F) :
    Mode → Answer F
  | .line => restriction r e (through z.2.2.1 v) a
  | .full => store (script r e c (facing i o) z a)
  | .prior j => short (prefixReply r e c (facing (!i) o) z.1 z.2.1 a j (past j z.2.2.1))
  | .skip => 0

omit [Field F] [Fintype F] in
/-- Reading a replaced address at its role recovers the inserted address. -/
lemma key_insert_slot (t : Bool) (x : Addr F) (p : First.Pair F) : key t (insert t x p) = x := by
  cases t <;> rfl

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- The local query agrees with the typed address selected from the seed. -/
lemma query_at (i : Bool) (s : Shared F) (v : Private F) (h : play d v.1 ≠ .skip) :
    query d i (showTo d s v) =
      place s.2 (role i (bit d s.1.1) (bit d s.1.2) (play d v.1)) := by
  cases hl : play d v.1 <;>
    simp only [query,showTo,mode,tag,word,flag,cover,hl,role,side,place,
      single,masked,key_insert_slot,reduceCtorEq,ite_false,ite_true]
  exact False.elim (h hl)

/-- The locally computed answer agrees with the seed expression. -/
lemma local_at (i : Bool) (s : Shared F) (v : Private F) (a : Record F) :
    localReply r e c d i (showTo d s v) a =
      jointReply r e c i (bit d s.1.1) (bit d s.1.2) s.2 (bearing v) a (play d v.1) := by
  cases hl : play d v.1 <;>
    simp only [localReply,query,atLine,showTo,mode,tag,word,flag,dir,cover,hl,side,
      single,masked,extracted,jointReply,bearing,through]

end

/-! The two orientations of old records on the same state (sec:intermediate). -/
section

/-- The typed addresses seen by a comparison. -/
def Compatible (x y : Typed F) (a b : Record F) : Prop :=
  (x = y → a = b) ∧
  (x.1 = false → y.1 = true → (original e).V x.2 y.2 a b = true) ∧
  (x.1 = true → y.1 = false → (original e).V y.2 x.2 b a = true)

omit [CharP F 2] in
/-- Old witnesses synchronize repeated addresses and pass every cross-type question. -/
theorem typed :
    ∃ (Z D : Type) (_ : Fintype D) (S : Synchronous Z D) (l : Typed F → Z)
      (f : Typed F → D → Record F),
    ∀ x y a b, S.corr (l x) (l y) a b ≠ 0 → Compatible e x y (f x a) (f y b) := by
  obtain ⟨Z,D,_,S,l,h,f,g,win⟩ := perfect e
  let u (x : Typed F) := if x.1 then h x.2 else l x.2
  let v (x : Typed F) := if x.1 then g x.2 else f x.2
  refine ⟨Z,D,_,S,u,v,?_⟩
  intro x y a b ha
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact congrArg (v x) (S.agree _ _ _ ha)
  · intro hx hy
    simp only [u,v,hx,hy,Bool.false_eq_true,ite_true,ite_false] at ha ⊢
    exact win _ _ _ _ ha
  · intro hx hy
    rw [S.symmetric] at ha
    simp only [u,v,hx,hy,Bool.false_eq_true,ite_true,ite_false] at ha ⊢
    exact win _ _ _ _ ha

/-- Compatible records give equal initial claims in opposite script orientations. -/
lemma match_script (q : Fintype.card F = 2^18) (z : Geo F) (o : Bool)
    (a b : Record F) (h : Compatible e (place z o) (place z (!o)) a b) :
    Arc.init (script r e c o z a) = Arc.init (script r e c (!o) z b) := by
  rw [start,start]
  cases o
  · exact First.same r e c z.1 q (h.2.1 rfl rfl) z.2.1
  · exact (First.same r e c z.1 q (h.2.2 rfl rfl) z.2.1).symm

end

/-! Honest play in all ordered modes. -/
section
variable (q : Fintype.card F = 2^18)

include q in
/-- The two honest summaries coincide in all ordered pairs of modes (sec:intermediate). -/
lemma coincide (t o : Bool) (z : Geo F) (v w : Bearing F)
    (a b : Record F) (m n : Mode)
    (h : m ≠ .skip → n ≠ .skip → Compatible e
      (place z (role false t o m)) (place z (role true t o n)) a b) :
    summary r e c false t o z v.2 m n (jointReply r e c false t o z v a m) =
    summary r e c true t o z w.2 n m (jointReply r e c true t o z w b n) := by
  cases m <;> cases n <;> simp only [summary]
  · have k := (h (by decide) (by decide)).1 rfl
    rw [k]
    simp only [jointReply,at_through]
  · simp only [jointReply,at_through,read_store,finish,Bool.not_false]
    by_cases ht : t = facing true o
    · subst t
      rw [(h (by decide) (by decide)).1 rfl]
    · simp only [if_neg ht]
  · simp only [jointReply,at_through,read_store,finish,Bool.not_true]
    by_cases ht : t = facing false o
    · subst t
      rw [(h (by decide) (by decide)).1 rfl]
    · simp only [if_neg ht]
  · simp only [jointReply,read_store]
    exact congrArg singleton (match_script r e c q z o a b (h (by decide) (by decide)))
  · simp only [jointReply,read_store,read_short,correct,Bool.not_true]
    rw [(h (by simp) (by simp)).1 rfl]
  · simp only [jointReply,read_store,read_short,correct,Bool.not_false]
    rw [(h (by simp) (by simp)).1 rfl]

end

/-! Honest strategy on supported and unsupported cells (sec:intermediate). -/
variable (d : Control F)

section
variable (q : Fintype.card F = 2^18)

include q

/-- Compatible old records pass the visible verifier even off the question support. -/
theorem compatible_win (x y : Prompt F) (a b : Record F)
    (h : Compatible e (query d false x) (query d true y) a b) :
    (game r e c d).V x y (localReply r e c d false x a) (localReply r e c d true y b) =
      true := by
  simp only [game,cell,decide_eq_true_eq]
  by_cases p : ∃ s, pair d s = (x,y)
  · obtain ⟨⟨s,v,w⟩,he⟩ := p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [visible_at,actual]
    split
    · simp only [idealTest,compareAt,ask,take,Bool.false_eq_true,ite_false,ite_true,
        local_at] at h ⊢
      exact coincide r e c q _ _ s.2 (bearing v) (bearing w) a b _ _ (fun i j => by
        rw [query_at d false s v i,query_at d true s w j] at h
        exact h)
    · rfl
  · rw [visible,dif_neg p]
    rfl

/-- A synchronous list witnessing perfect play on every question pair. -/
theorem mirrors : Mirrors (game r e c d).V := by
  obtain ⟨Z,D,_,S,l,f,h⟩ := typed e
  refine ⟨Z,D,_,S,fun x => l (query d false x),fun y => l (query d true y),
    fun x a => localReply r e c d false x (f (query d false x) a),
    fun y b => localReply r e c d true y (f (query d true y) b),?_⟩
  exact fun x y a b k => compatible_win r e c d q x y _ _ (h _ _ _ _ k)

/-- The one-slot physical game has perfect commuting value. -/
theorem co : (game r e c d).coValue = 1 :=
  Mirrors.co_one _ (mirrors r e c d q) (by rw [total]; norm_num)

end

/-! The intermediate game on 65,536 independent coordinates. -/

/-- The correlated game before the square (sec:intermediate). -/
def intermediate := (game r e c d).pow 65536

variable (q : Fintype.card F = 2^18)
include q

/-- Carry perfect commuting witness data to the 65536-coordinate intermediate game
(sec:intermediate). -/
theorem joint_mirrors : Mirrors (intermediate r e c d).V := by
  obtain ⟨Z,D,_,S,l,h,f,g,win⟩ := mirrors r e c d q
  refine ⟨_,_,_,S.pow 65536,fun x i => l (x i),fun y i => h (y i),
    fun x a i => f (x i) (a i),fun y b i => g (y i) (b i),?_⟩
  intro x y a b k
  simp only [intermediate,Game.pow,decide_eq_true_eq]
  exact fun i => win _ _ _ _ (S.proj k i)

/-- Last display of sec:intermediate with genuine finite and commuting values. -/
theorem repeated :
    (intermediate r e c d).coValue = 1 ∧
    (intermediate r e c d).qValue < 1-20986/100000 := by
  have v := certified_power (game r e c d)
    (A:=2048) (B:=217) (n:=65536) (g:=341546361752/100)
    (comparison r e c d) (finite r e c d q) (by norm_num)
    (co r e c d q) (correlation r e c d)
    (by norm_num [passRate]) (by norm_num [passRate])
    (by decide) (by norm_num [passRate]) (by decide)
    (fun _ _ b m _ a => RateCert.iterate b m a)
  exact ⟨v.1,v.2.trans_lt RateCert.cutoff⟩

end MIPStar.GapFormal.ScalePrice.First.Slot
