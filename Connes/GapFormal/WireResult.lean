import Connes.GapFormal.ChallengeLaw
import Connes.GapFormal.FromRecovery
import Connes.GapFormal.SyncSwap

/-! Dinur/paper/costprices.tex. Simultaneous equalities are a single
comparison. Every equality depends only on the transmitted fields (sec:prices). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
variable [Nonempty F]

namespace Protocol

variable (e : Protocol X Y F)

section

/-- Boolean coordinates for all possible readout pairs. -/
abbrev Blocks (F : Type) := (Reply F → Bool) × (Reply F → Bool) → Bool

/-- Left tuple of active comparison bits with inactive entries set to false. -/
def takeL (x y : Prompt X Y F) (b : Reply F) : Blocks F :=
  fun z => if e.Edge x y z.1 z.2 then z.1 b else false
/-- Right tuple of active comparison bits with inactive entries set to false. -/
def takeR (x y : Prompt X Y F) (b : Reply F) : Blocks F :=
  fun z => if e.Edge x y z.1 z.2 then z.2 b else false

section Pure
omit [Fintype X] [Fintype Y] [Nonempty F]

/-- One tuple equality expresses every ordered comparison at the visible pair. -/
lemma collect (x y : Prompt X Y F) (b d : Reply F) :
    e.check x y b d ↔ e.takeL x y b = e.takeR x y d := by
  constructor
  · intro h
    funext z
    unfold takeL takeR
    split
    · exact h _ _ ‹_›
    · rfl
  · intro h f g he
    have := congrFun h (f,g)
    simpa only [takeL,takeR,if_pos he] using this

/-- Changing unused reply fields preserves acceptance in the given order. -/
lemma respects {x y : Prompt X Y F} {b b' d d' : Reply F}
    (h : e.check x y b d) (hb : Same x b' b) (hd : Same y d' d) :
    e.check x y b' d' := by
  intro f g he
  have hh := h f g he
  cases he <;> simp only [line,batch,full,short,Same,point,triple,fields] at hb hd hh ⊢ <;>
    rw [hb,hd] <;> exact hh

/-- The two-batch pilot always accepts. -/
lemma pilot (i : Site X Y) (u v : Batch F) (b d : Reply F) :
    e.verify (batch i u) (batch i v) b d := by
  apply decide_eq_true
  constructor <;> intro f g h <;> cases h

end Pure

omit [Nonempty F]
variable (m : Menu (Prompt X Y F))

/-- Combining both orders gives a comparison game. -/
theorem compares : Comparison (m.physical e.verify) := by
  refine ⟨Blocks F × Blocks F,inferInstance,
    fun x y b => (e.takeL x y b,e.takeR y x b),
    fun x y d => (e.takeR x y d,e.takeL y x d),?_⟩
  intro x y b d
  change e.verify x y b d = true ↔ _
  rw [verify,decide_eq_true_eq,e.collect,e.collect,Prod.mk.injEq,eq_comm (a:=e.takeL y x d)]

/-- The physical verifier depends only on the fields recovered by the codec. -/
theorem visible {c : Codec widths (Prompt X Y F) (Reply F)}
    (h : ∀ x b, Same x (c.get x (c.put x b)) b) : Visible (m.physical e.verify) c c := by
  intro x y b d hv
  have g := of_decide_eq_true (show e.verify x y b d from hv)
  exact decide_eq_true ⟨e.respects g.1 (h _ _) (h _ _),e.respects g.2 (h _ _) (h _ _)⟩

end

/-! Dinur/paper/costscaleprice.tex. The 23 visible probabilities
are exact even though the two endpoints share 19 formats (sec:scaleprice). -/
variable {L I J : Type} [Fintype I] [Fintype J] [DecidableEq F]
  (d : Decoder.Addresses X Y L L I J Weight F)

section

/-- Compute the uniform prefix stage distribution on the format indices. -/
lemma stage_mass (i : Format) :
    Sampler.stages.E (fun j => if stage j = i then 1 else 0) = profile .short i := by
  have iff : style i = .short ↔ 3 ≤ i.val ∧ i.val < 21 := by fin_cases i <;> decide
  simp only [profile,iff]
  split
  · rename_i h
    let j : Fin 18 := ⟨i.val-3,by omega⟩
    have he : stage j = i := Fin.ext (by simp only [stage,j]; omega)
    rw [Draw.E,sum_eq_single j]
    · simp [he,Sampler.stages,Draw.uniform,fraction]
    · intro k _ hne
      have e : stage k ≠ i := fun eq => hne (Fin.ext
        (Nat.add_right_cancel (congrArg Fin.val (eq.trans he.symm))))
      simp [e]
    · simp
  · rename_i h
    have e (j : Fin 18) : stage j ≠ i := by
      intro hi
      have g := congrArg Fin.val hi
      simp only [stage] at g
      omega
    simp only [e,if_false,Draw.const]

/-- Compute the non-prefix style probabilities by averaging the two address types. -/
lemma first_mass (i : Format) :
    (((if (0:Format) = i then (1:ℝ) else 0)+(if (21:Format) = i then 1 else 0))/2 =
      profile .line i) ∧
    (((if (1:Format) = i then (1:ℝ) else 0)+(if (22:Format) = i then 1 else 0))/2 =
      profile .batch i) ∧
    ((if (2:Format) = i then (1:ℝ) else 0) = profile .full i) := by
  fin_cases i <;> norm_num [profile,style,fraction,Fin.ext_iff] <;> simp

omit [Fintype F] [Nonempty F] in
/-- Each original address law contributes half the symmetric address average. -/
lemma address_mix (g : Site X Y → ℝ) :
    d.anchors.sample.E (fun z => g (d.anchors.addr z)) =
    (d.α.E (fun x => g (.inl x))+d.β.E (fun y => g (.inr y)))/2 := by
  change d.order.E _ = _
  rw [d.order_E]
  simp only [Decoder.Addresses.anchors,Bool.false_eq_true,if_false,if_true,Draw.const]

/-- The actual sampler realizes the prescribed format profile. -/
theorem profile_law : (e.sampler d).menu.Profile kind := by
  intro s i
  let v := fun j : Format => if j = i then (1:ℝ) else 0
  change ((e.sampler d).menu.side s).E (fun x => v (kind x)) = _
  cases s
  · simp only [sampler,Sampler.menu,Sampler.loc,localTests,Draw.bind_E,Draw.map_E,line,kind,
      Draw.const]
    rw [address_mix d (fun a => v (a.elim (fun _ => 0) (fun _ => 21)))]
    simpa only [Sum.elim_inl,Sum.elim_inr,Draw.const] using (first_mass i).1
  · simp only [sampler,Sampler.menu,Sampler.loc,localTests,Draw.bind_E,Draw.map_E,batch,kind,
      Draw.const]
    rw [address_mix d (fun a => v (a.elim (fun _ => 1) (fun _ => 22)))]
    simpa only [Sum.elim_inl,Sum.elim_inr,Draw.const] using (first_mass i).2.1
  · simp only [sampler,Sampler.menu,Sampler.fullSide,Draw.map_E,full,kind,Draw.const]
    exact (first_mass i).2.2
  · simp only [sampler,Sampler.menu,Sampler.shortSide,Draw.map_E,Draw.product_E,short,
    kind,Draw.const]
    exact stage_mass i

/-- The actual verifier accepts on the passive pilot pairs. -/
theorem passive : (e.sampler d).Passive e.verify := by
  intro i x y hx hy b c
  obtain ⟨u,_,rfl⟩ := preimage (p:=e.batches) (f:=batch i) hx
  obtain ⟨v,_,rfl⟩ := preimage (p:=e.batches) (f:=batch i) hy
  exact e.pilot i u v b c

end

/-! Dinur/paper/costpacked.tex and costtranscript.tex. General readout
of a label, its partial sums and its degree-56 reports (sec:packed). -/
section

/-- All displayed identities hold at a fixed label. Failure can use a default label since it is
excluded from successful comparisons. -/
structure Book where
  reading : L → Point F → F
  word : L → Line F → Word F
  honest : ∀ l z w, (e.lines z).w w ≠ 0 → e.scalar z (word l w) = reading l z
  sums : Pair X Y → Point F → Fin 19 → L → F
  reports : Pair X Y → (j : Fin 18) → Past F j → L → Report F
  first : ∀ i z, sums i z 0 = d.anchors.start i
  last : ∀ i z l, sums i z (Fin.last 18) l = e.last i z (reading l z)
  before : ∀ i z j l, sums i z j.castSucc l = e.total (reports i j (past j z) l)
  after : ∀ i z j l, sums i z j.succ l = e.eval (z j) (reports i j (past j z) l)

variable (b : e.Book d)

/-- Read the reported claims and the true partial sums along the same continuation. -/
def claims : Claims d.anchors (Reply F) (Packet F) where
  tell _ _ j r := r.2.2.1.1 j
  truth i r := b.sums i r.1
  first i r := b.first i r.1

/-- The cross comparison checks equality of the two initial claims. -/
theorem initial : (e.sampler d).Initial (e.claims d b) e.verify := by
  rintro ⟨i,r,u⟩ a c h
  exact e.test (f:=fun a => a.2.2.1.1 0) (g:=fun c => c.2.2.1.1 0)
    (x:=full (back i) u) (y:=full i r) (b:=a) (d:=c) h (Edge.B i r u)

omit [Fintype X] [Fintype Y] [Nonempty F] [DecidableEq F]

/-- A passing pair of lines has equal values at the selected point. -/
theorem compare_line {i : Site X Y} {z : Point F} {w v : Line F}
    (hw : (e.lines z).w w ≠ 0) (hv : (e.lines z).w v ≠ 0)
    {a c} (h : e.verify (line i w) (line i v) a c) :
    e.scalar z a.1 = e.scalar z c.1 :=
  e.test (f:=fun a => e.scalar z a.1) (g:=fun c => e.scalar z c.1) h
    (Edge.P i z w v hw hv)

/-- A passing batch digest matches the compressed line value at the sampled slot. -/
theorem compare_batch {i : Site X Y} {u : Batch F} {s : Fin 12} {w : Line F}
    (hw : (e.lines (e.atSlot u s)).w w ≠ 0)
    {a c} (h : e.verify (line i w) (batch i u) a c) :
    e.compress u s (e.scalar (e.atSlot u s) a.1) = c.2.1 s :=
  e.test (f:=fun a => e.compress u s (e.scalar (e.atSlot u s) a.1))
    (g:=fun c => c.2.1 s) h (Edge.J i u s w hw)

/-- A passing line and full prompt agree on the final claim. -/
theorem compare_full {i : Pair X Y} {r : Packet F} {w : Line F}
    (hw : (e.lines r.1).w w ≠ 0) {a c} (h : e.verify (line (front i) w) (full i r) a c) :
    e.point i r a = c.2.2.1.1 (Fin.last 18) :=
  e.test (f:=e.point i r) (g:=fun c => c.2.2.1.1 (Fin.last 18)) h (Edge.A i r w hw)

/-- A passing prefix agrees on both adjacent claims and the hash. -/
theorem compare_prefix {i : Pair X Y} {r : Packet F} {j : Fin 18}
    {a c} (h : e.verify (full i r) (short i j (past j r.1)) a c) :
    triple j a = e.fields r j c := e.test (f:=triple j) (g:=e.fields r j) h (Edge.C i r j)

end

/-! Dinur/paper/costdirect.tex. Discharge the prefix and endpoint
sampling conditions from collision bounds and the local checks (sec:direct). -/
variable (b : e.Book d)

section

/-- The concrete line tests satisfy the required endpoint comparison rules. -/
def pointTest : (e.sampler d).PointTest (e.claims d b) e.verify where
  value := e.point
  law i v := by
    simp only [sampler,Sampler.loc,localTests,together,data,Draw.map_E,Draw.bind_E,
      Draw.product_E,Draw.const]
    rfl
  pair i r x y hx hy := by
    obtain ⟨w,hw,rfl⟩ := preimage (p:=e.lines r.1) (f:=line (front i)) hx
    obtain ⟨v,hv,rfl⟩ := preimage (p:=e.lines r.1) (f:=line (front i)) hy
    intro a c h
    exact congrArg (e.last i r.1) (e.compare_line hw hv h)
  check i r x hx := by
    obtain ⟨w,hw,rfl⟩ := preimage (p:=e.lines r.1) (f:=line (front i)) hx
    exact fun a c h => e.compare_full (i:=i) (r:=r) hw h
  reverse i r x hx := by
    obtain ⟨w,hw,rfl⟩ := preimage (p:=e.lines r.1) (f:=line (front i)) hx
    exact fun a c h => (e.compare_full (i:=i) (r:=r) hw (e.swap h)).symm

omit [Fintype X] [Fintype Y] [Nonempty F] [DecidableEq F] in
/-- Identify the prefix comparison with the two public fields and their independent tag. -/
lemma matching (i : Pair X Y) (j : Fin 18) (u : Point F) (z : Packet F)
    {a c} (h : e.verify (full i (join j u z)) (short i j (past j u)) a c) :
    triple j a = HS.jointLabel (HS.fields e.total
      (fun v : Point F => e.eval (v j))) e.hash z c.2.2.2 := by
  have hv := e.compare_prefix (i:=i) (r:=join j u z) (j:=j) (a:=a) (c:=c)
    (by rwa [past_join])
  rw [fields,now] at hv
  exact hv

/-- Build the prefix test family from the two verified collision bounds. -/
def prefixTests (h : HS.Collision (Draw.uniform F) e.eval W.rootError)
    (g : HS.Collision (Draw.uniform Index) e.hash W.collision) :
    (e.sampler d).PrefixRules (e.claims d b) e.verify
      (Report F) (Point F) (Point F) Index Nine where
  past := Draw.uniform _
  future := Draw.uniform _
  key := Draw.uniform _
  join := join
  law := merged
  prev i j u := short i j (past j u)
  same i j u z := congrArg (short i j) (past_join j u z)
  total := e.total
  eval j v := e.eval (v j)
  tag := e.hash
  roots j := by
    intro x y hn
    rw [present j (fun z => if e.eval z x = e.eval z y then 1 else 0)]
    exact h x y hn
  list := g
  report _ _ _ a := a.2.2.2
  trueP i j u := b.reports i j (past j u)
  inEq i j u z := by
    funext l
    simp only [claims,b.before,past_join]
  outEq i j u z := by
    funext l
    simp only [claims,b.after,past_join,now]
  readHash _ _ j a := a.2.2.1.2 j
  matched i j u z _ _ := e.matching i j u z
  opposite i j u z _ _ h := (e.matching i j u z (e.swap h)).symm

end

/-! Dinur/paper/costdirect.tex, costreuse.tex. The old mirrored
measurement at the prompt's address supplies one label. Answer all
compatible local checks from that label (sec:direct). -/
section
variable {Z D : Type} [Fintype D] (S : Synchronous Z D) (q : Site X Y → Z)
  (read : Site X Y → D → L)

/-- Construct a prompt-specific reply from the old label and its polynomial record. -/
def respond : Prompt X Y F → L → Reply F
  | .inl z, l => (b.word l z.2, Classical.arbitrary _)
  | .inr (.inl z), l =>
    (Classical.arbitrary _,fun s => e.compress z.2 s (b.reading l (e.atSlot z.2 s)),
      Classical.arbitrary _)
  | .inr (.inr (.inl (i,r))), l =>
    (Classical.arbitrary _, Classical.arbitrary _,
      (fun j => b.sums i r.1 j l,fun j => e.hash r.2 (b.reports i j (past j r.1) l)),
      Classical.arbitrary _)
  | .inr (.inr (.inr (i,⟨j,u⟩))), l =>
    (Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,b.reports i j u l)

/-- Read the label from the synchronous outcome at the prompt's local address. -/
def answer (x : Prompt X Y F) (a : D) := e.respond d b x (read (site x) a)

/-- Equality for every pair of perfect records and every weight index. -/
def Accurate : Prop :=
  ∀ x y a c, S.corr (q (.inl x)) (q (.inr y)) a c ≠ 0 →
    ∀ k, d.f x y k (read (.inl x) a) = d.g x y k (read (.inr y) c)

variable (h : Accurate d S q read)
include h
omit [Nonempty F] [Fintype F] in
/-- The two supported labels agree on the initial cross comparison. -/
lemma crossed (i : Pair X Y) (a c : D)
    (hc : S.corr (q (front (back i))) (q (front i)) a c ≠ 0) :
    d.anchors.start (back i) (read (front (back i)) a) =
      d.anchors.start i (read (front i) c) := by
  rcases i with ⟨o,x,y,k⟩
  cases o
  · exact (h x y c a (by rw [S.symmetric]; exact hc) k).symm
  · exact h x y a c hc k

/-- Honest replies satisfy every compatible ordered comparison. -/
lemma honest_check (x y : Prompt X Y F) (a c : D)
    (hc : S.corr (q (site x)) (q (site y)) a c ≠ 0) :
    e.check x y (e.answer d b read x a) (e.answer d b read y c) := by
  intro f g he
  cases he with
  | P i z v w hv hw k =>
    have eq := S.agree (q i) a c hc
    subst c
    simp only [answer,respond,site,line,b.honest _ _ _ hv,b.honest _ _ _ hw]
  | J i u s w hw k =>
    have eq := S.agree (q i) a c hc
    subst c
    simp only [answer,respond,site,line,batch,b.honest _ _ _ hw]
  | A i r w hw k =>
    have eq := S.agree (q (front i)) a c hc
    subst c
    simp only [answer,respond,site,line,full,point,b.honest _ _ _ hw,b.last]
  | C i r j k =>
    have eq := S.agree (q (front i)) a c hc
    subst c
    simp only [answer,respond,site,full,short,triple,fields,b.before,b.after]
  | B i r u k =>
    simp only [answer,respond,site,full,b.first]
    exact congrArg k (crossed d S q read h i a c hc)

include b in
/-- Use the same synchronous strategy to supply all required perfect mirrors. -/
theorem perfect : Mirrors e.verify := by
  refine ⟨Z,D,inferInstance,S,fun x => q (site x),fun y => q (site y),
    e.answer d b read,e.answer d b read,?_⟩
  intro x y a c hc
  refine decide_eq_true ⟨e.honest_check d b S q read h x y a c hc,
    e.honest_check d b S q read h y x c a ?_⟩
  rwa [S.symmetric]

end

/-! Assemble the complete capped game
from the previous game and the line and polynomial constructions. -/
variable [Fintype L] [Nonempty L] [Nonempty X]

/-- sec:scaleprice. Realize the trial with the protocol codec and its synchronous strategy. -/
theorem result_trial (n : Sizes X Y F)
    (hd : FiniteOdds d.anchors.sample)
    (hl : ∀ z, FiniteOdds (e.lines z)) (hb : FiniteOdds e.batches)
    (hp : Coupled e.usual e.usual e.together W.s₀)
    (hj : Coupled e.usual e.batches e.packed W.sj)
    (hr : HS.Collision (Draw.uniform F) e.eval W.rootError)
    (ht : HS.Collision (Draw.uniform Index) e.hash W.collision)
    {Z D : Type} [Fintype D] (S : Synchronous Z D)
    (q : Site X Y → Z) (read : Site X Y → D → L)
    (h : Accurate d S q read)
    (u : (e.sampler d).Recovers (e.claims d b) (e.pointTest d b)) :
    HasTrial := by
  obtain ⟨c,hk,hc⟩ := n.codec
  exact (e.sampler d).from_recovery_trial (e.claims d b) (e.pointTest d b)
    (e.prefixTests d b hr ht) d.sound (e.valid d hp hj) (e.initial d b) (e.passive d)
    (e.rational d hd hl hb) c (by rw [hk]; exact e.profile_law d)
    (e.compares _) (e.perfect d b S q read h) (e.visible _ hc) u

end Protocol
end MIPStar.GapFormal.ScalePrice.Wire
