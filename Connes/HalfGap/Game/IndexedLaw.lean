import Connes.HalfGap.Base
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.SlotBits
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.TestImage
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.WideCoarse

/-! After averaging both marks, each side keeps a uniform mark in every format pair. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

def actual (g : Entry → Entry → ℝ) :=
  coin.E fun i => coin.E fun j => coin.E fun c => coin.E fun d =>
    onDuty.E fun u => onDuty.E fun v =>
      (shade.product shade).E fun x => (coin.product coin).E fun y =>
        g (role false u (atBit x i) (atBit y c),i,c) (role true v (atBit x j) (atBit y d),j,d)

lemma both (i j c d : Bool) (g : Form → Form → ℝ) :
    (onDuty.E fun u => onDuty.E fun v =>
      (shade.product shade).E fun x => (coin.product coin).E fun y =>
        g (role false u (atBit x i) (atBit y c)) (role true v (atBit x j) (atBit y d))) =
    indexed (xor i j) (xor c d) g := by
  rw [← modes]
  refine Draw.cong _ fun u => Draw.cong _ fun v => ?_
  rw [← from_shared shade i j (fun w z => same coin (xor c d)
    (fun r t => g (role false u w r) (role true v z t)))]
  exact Draw.cong _ fun x => from_shared coin c d
    (fun r t => g (role false u (atBit x i) r) (role true v (atBit x j) t))

theorem law (g : Entry → Entry → ℝ) : actual g = table g := by
  have h : actual g = coin.E fun i => coin.E fun j => coin.E fun c => coin.E fun d =>
      indexed (xor i j) (xor c d) (fun x y => g (x,i,c) (y,j,d)) :=
    Draw.cong _ fun i => Draw.cong _ fun j => Draw.cong _ fun c => Draw.cong _ fun d =>
      both i j c d (fun x y => g (x,i,c) (y,j,d))
  rw [h]
  simp only [indexed,table,key,Draw.map_E,Draw.product_E,related,Draw.sum,Draw.scale]
variable (x y : Form)

lemma first (g : Mark → ℝ) :
    (key x y).E (fun z => g z.1) = (U Mark).E g := by
  rw [key,Draw.map_E,Draw.product_E,ScalePrice.Wire.uniform_prod]
  refine Eq.trans ?_ (marginal (byIndex x y) (fun u => coin.E fun v => g (u,v))).1
  exact Draw.cong _ fun z => (marginal (byRole x y) (fun v => g (z.1,v))).1

lemma second (g : Mark → ℝ) :
    (key x y).E (fun z => g z.2) = (U Mark).E g := by
  rw [key,Draw.map_E,Draw.product_E,ScalePrice.Wire.uniform_prod]
  refine Eq.trans ?_ (marginal (byIndex x y) (fun u => coin.E fun v => g (u,v))).2
  exact Draw.cong _ fun z => (marginal (byRole x y) (fun v => g (z.2,v))).2

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Separate the eight pilot and shared field entries from the geometry. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
variable {F : Type} [Field F] [Fintype F] (d : Control F)

abbrev Aux (F : Type) := (V F × V F) × Details F

def shuffle (F : Type) : Corners F × Aux F ≃ Vault F where
  toFun z := ((z.1.1,z.1.2.1),(z.2.1,z.1.2.2),z.2.2)
  invFun z := ((z.1.1,z.1.2,z.2.1.2),z.2.1.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def pack (i j c d u v : Bool) (w b : Mark) (t o : Bool) : Binary :=
  (((i,c,u),(j,d,v)),w,(t,o),b)

lemma move (g : Binary → ℝ) :
    coins.E g =
      coin.E fun i => coin.E fun j => coin.E fun c => coin.E fun d =>
        onDuty.E fun u => onDuty.E fun v => (shade.product shade).E fun w =>
          (coin.product coin).E fun b => coin.E fun t => coin.E fun o =>
            g (pack i j c d u v w b t o) := by
  simp only [coins,duty,Draw.product_E,pack]
  refine Draw.cong _ fun i => ?_
  conv_lhs =>
    enter [2,c]
    rw [Draw.flip]
  rw [Draw.flip]
  refine Draw.cong _ fun j => Draw.cong _ fun c => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun d => Draw.cong _ fun u => Draw.cong _ fun v =>
    Draw.cong _ fun w => Draw.cong _ fun z => ?_
  conv_lhs =>
    enter [2,t]
    rw [Draw.flip]
  rw [Draw.flip]
  refine Draw.cong _ fun b => ?_
  conv_lhs =>
    enter [2,t]
    rw [Draw.flip]
  rw [Draw.flip]

def run (z : Back) (q : Binary) (a : Aux F) := shuffle F (rebuild d z q,a)

theorem scatter (g : Vault F → ℝ) :
    (U (Vault F)).E g = (U Back).E fun z => coins.E fun q => (U (Aux F)).E fun a =>
      g (run d z q a) := by
  rw [← uniform_equiv (shuffle F) g,uniform_prod,panels]
  rfl

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Recover a visible pilot and its selected shared proposal from the ordered format. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
open ScalePrice.First ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open ScalePrice.Feed (side mask onLine)
open Form
variable {F : Type} [Field F] (d : Control F) (z : Back)
    (k : Bool) (a : Private) (i c u : Bool) (w h : Mark) (t o : Bool)

def kind (k i c u : Bool) (w h : Mark) : Entry :=
  (role k u (atBit w i) (atBit h c),i,c)

def front (p : Entry) :=
  (put d a (p.2.1,p.2.2,decide (p.1 ≠ idle)),
   if p.1 = idle then 0 else propose d (atBit z.2.1 p.2.1) (decide (p.1 = line)))

def paint (z : Back) (w : Mark) :=
  (propose d z.2.1.1 w.1,propose d z.2.1.2 w.2)

omit [Field F] in
lemma choose_color :
    atBit (paint d z w) i = propose d (atBit z.2.1 i) (atBit w i) := by
  cases i <;> rfl

lemma front_eq :
    (put d a (i,c,u),(Feed.select d (put d a (i,c,u))).get (paint d z w)) =
      front d z a (kind k i c u w h) := by
  rw [Feed.selected]
  change (_,if Feed.live (Feed.label d _) then atBit _ _ else 0) = _
  simp only [Feed.label,Feed.index,put,Equiv.apply_symm_apply,choose_color,front,kind,role]
  cases u <;> by_cases y : atBit w i = true <;> by_cases r : atBit h c = k <;>
    simp [send,Feed.live,r,y]

def stageM (j : Step) : Form → Mode
  | Form.line => .line
  | full => .full
  | pref => .prior j
  | idle => .skip

def chosen (p : Entry) := stageM a.1.2.2 p.1

lemma label_front (p : Entry) :
    Feed.label d (front d z a p).1 = send a.1 (decide (p.1 ≠ idle)) a.1.2.2 := by
  simp [front,Feed.label,put]

def tag : Form → Feed.Tag
  | Form.line => .line
  | idle => .pass
  | _ => .rare

lemma tag_front (p : Entry) :
    Feed.tag d (front d z a p) = tag p.1 := by
  rw [Feed.tag,label_front]
  rcases p with ⟨g,i,c⟩
  cases g <;> simp [front,tag,send,Feed.live,Feed.isLine,propose]

def high (q : Bool) (r : Bool) := Slot.castBit d.old (atBit z.2.2.2 q) r

def lineType := Slot.castBit d.old z.2.2.1.1 t

def fullType := Slot.castBit d.old z.2.2.1.2 o

def signs (q : Bool) : Form → F × F
  | Form.line => (lineType d z t,0)
  | full => (fullType d z o,high d z q k)
  | pref => (fullType d z o,high d z q (!k))
  | idle => (0,0)

def paints (v : V F × V F) : Flags F :=
  (v,(lineType d z t,fullType d z o),(high d z false h.1,high d z true h.2))

lemma select_sign :
    (Feed.first (F:=F) c).get (high d z false h.1,high d z true h.2) =
      high d z c (atBit h c) := by cases c <;> rfl

lemma flags_eq (v : V F × V F) :
    let p := kind k i c u w h
    (Feed.info d k (front d z a p)).get (paints d z h t o v) =
      (atBit v k,signs d z k t o c p.1) := by
  dsimp only
  rw [Feed.info_get,Feed.lane,Feed.orient,tag_front]
  have b (p : Entry) : Feed.indexB d (front d z a p).1 = p.2.2 := by
    simp [Feed.indexB,front,put]
  rw [b]
  have v' : (ScalePrice.Feed.side (F:=F) k).get v = atBit v k := by cases k <;> rfl
  simp only [paints,v',kind,role]
  cases u <;> cases atBit w i <;> simp only [Bool.false_eq_true,if_false,if_true]
  · rfl
  · rfl
  · by_cases e : atBit h c = k
    · simp only [e,if_true,tag,select_sign]; rfl
    · have l : atBit h c = !k := by
        cases k <;> cases h' : atBit h c <;> simp [h'] at e ⊢
      simp only [if_neg e,tag,if_true,select_sign]
      rw [l]; rfl
  · rfl

lemma mode_eq (p : Entry) (v : V F) :
    Feed.mode d k (front d z a p) (v,signs d z k t o p.2.2 p.1) = chosen a p := by
  rw [Feed.mode,tag_front,label_front]
  rcases p with ⟨q,i,c⟩
  cases q <;> cases k <;> simp [tag,signs,chosen,stageM,high,Slot.bit_cast,send,Feed.stage]

def prompt (p : Entry) (v : V F) (g : Geo F) (r : F) : Prompt F :=
  let h := signs d z k t o p.2.2 p.1
  (front d z a p,(v,h),mask (chosen a p) (Slot.bit d.old h.1) g-r • onLine (chosen a p) v)

def player (q : Binary) (k : Bool) :=
  let s := atBit q.1 k
  kind k s.1 s.2.1 s.2.2 q.2.1 q.2.2.2
variable [Fintype F] (q : Binary) (u' : Aux F)

omit [Fintype F] in
lemma front_run :
    Feed.visible d k (run d z q u') = front d z (atBit z.1 k) (player q k) := by
  cases k
  · exact front_eq d z false z.1.1 q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2.1 q.2.2.2
  · exact front_eq d z true z.1.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2.2

lemma info_run :
    Feed.screen d k (run d z q u') =
      (atBit u'.1 k,signs d z k q.2.2.1.1 q.2.2.1.2 (player q k).2.2 (player q k).1) := by
  rw [Feed.screen,front_run]
  let y := atBit q.1 k
  exact flags_eq d z k (atBit z.1 k) y.1 y.2.1 y.2.2 q.2.1 q.2.2.2
    q.2.2.1.1 q.2.2.1.2 u'.1

lemma chosen_run :
    Feed.format d k (run d z q u') = chosen (atBit z.1 k) (player q k) := by
  rw [Feed.format,front_run,info_run,mode_eq]

lemma prompt_run :
    Feed.ask d k (run d z q u') = prompt d z k (atBit z.1 k) q.2.2.1.1 q.2.2.1.2
      (player q k) (atBit u'.1 k) u'.2.1 (atBit u'.2.2 k) := by
  rw [Feed.ask,front_run,info_run,Feed.lastBlock,Feed.details_get,mode_eq]
  cases k <;> rfl

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Separate local aliases from fresh stage and line samples by permutation. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 3072
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)

/-- A fresh prefix stage and a line direction replace the corresponding visible padding. -/
abbrev Stuff (F : Type) := V F × Step

abbrev Noise (F : Type) := Stuff F × F

abbrev Context (F : Type) := Back × V F × V F

abbrev Scene (F : Type) := Geo F × Noise F × Noise F
variable {F : Type}

def substitute (p : Form) (y : Private) (v : V F) (s : Stuff F) : Private × V F × Stuff F :=
  match p with
  | .line => (y,s.1,v,s.2)
  | .pref =>
    (((y.1.1,y.1.2.1,s.2),y.2),v,s.1,y.1.2.2)
  | _ => (y,v,s)

def rearrange (x y : Form) :
    Context F × Scene F → (Back × Aux F) × Stuff F × Stuff F := fun p =>
  let z := p.1.1
  let u := substitute x z.1.1 p.1.2.1 p.2.2.1.1
  let v := substitute y z.1.2 p.1.2.2 p.2.2.2.1
  ((((u.1,v.1),z.2),(u.2.1,v.2.1),p.2.1,p.2.2.1.2,p.2.2.2.2),u.2.2,v.2.2)

def undo (x y : Form) :
    (Back × Aux F) × Stuff F × Stuff F → Context F × Scene F := fun p =>
  let z := p.1.1
  let r := p.1.2
  let u := substitute x z.1.1 r.1.1 p.2.1
  let v := substitute y z.1.2 r.1.2 p.2.2
  ((((u.1,v.1),z.2),u.2.1,v.2.1),r.2.1,(u.2.2,r.2.2.1),v.2.2,r.2.2.2)

def exchange (x y : Form) :
    Context F × Scene F ≃ (Back × Aux F) × Stuff F × Stuff F where
  toFun := rearrange x y
  invFun := undo x y
  left_inv p := by cases x <;> cases y <;> rfl
  right_inv p := by cases x <;> cases y <;> rfl

lemma refresh [Field F] [Fintype F] (x y : Form) (g : Back → Aux F → ℝ) :
    (U Back).E (fun z => (U (Aux F)).E (g z)) =
      (U (Context F)).E (fun c => (U (Scene F)).E fun v =>
        g (rearrange x y (c,v)).1.1 (rearrange x y (c,v)).1.2) := by
  have h := uniform_equiv (exchange (F:=F) x y)
    (fun z => g z.1.1 z.1.2)
  rw [uniform_prod,uniform_prod (X:=Back × Aux F)] at h
  simp only [Draw.const] at h
  rw [uniform_prod (X:=Back) (Y:=Aux F)] at h
  simp only [exchange,Equiv.coe_fn_mk] at h
  exact h.symm

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Resample the untested slots in a surviving arbitrary joint strategy. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Early
open ScalePrice Signal Finset
open scoped Classical MatrixOrder
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {n j : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} (S : GapFormal.Play n X Y A B ι κ)
  (T : Finset (Fin n)) {c : X → Y → ℝ} {p : ℝ}

lemma fresh (ht : G.total ≠ 0) (f : Sample n X Y → ℝ) :
    expect G (fun z => expect G (fun y => f (fixAt T z y))) = expect G f := by
  let F := fun p : Sample n X Y × Sample n X Y => GapFormal.prob G p.1 * GapFormal.prob G p.2 * f p.1
  let σ := Function.Involutive.toPerm _ (swap_inv (X:=X) (Y:=Y) T)
  have e := Equiv.sum_comp σ F
  have he (p) : F (σ p) = GapFormal.prob G p.1 * GapFormal.prob G p.2 * f (fixAt T p.1 p.2) := by
    apply congrArg (· * f (fixAt T p.1 p.2))
    change GapFormal.prob G (fixAt T p.1 p.2) * GapFormal.prob G (fixAt T p.2 p.1) = _
    simp only [GapFormal.prob,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ T <;> simp [fixAt,h,mul_comm]
  have hn : ∑ y : Sample n X Y, GapFormal.prob G y = 1 := by
    simpa only [expect,mul_one] using expect_const (n:=n) G ht 1
  simp only [he] at e
  simp only [F,Fintype.sum_prod_type] at e
  simp only [← Finset.sum_mul,← Finset.mul_sum,hn,mul_one] at e
  simp only [expect,Finset.mul_sum]
  simpa only [mul_assoc,Finset.mul_sum] using e

theorem fixed [Nonempty X] [Nonempty Y] {k : X → Y → A → B → ℝ}
    (ht : G.total ≠ 0) (cmp : Comparison G) (hp : 0 < p) (h : UnitCost G k 8690) :
    expect G (ScalePrice.score G S k T) ≤ 8690 * budget p (survive G S T) := by
  change _ ≤ 8690 * budget p (expect G (given G S T))
  rw [← fresh T ht,← fresh T ht (given G S T),budget,
    ← expect_scale,← expect_const (n:=n) G ht p,← expect_sub,← expect_scale,← expect_scale]
  simp only [expect_const G ht]
  exact expect_mono _ fun z => h.mask S ht cmp (by norm_num) hp T z

def tariff (G : Game X Y A B) (c : X → Y → ℝ) (x : X) (y : Y) (a : A) (b : B) :=
  0.99999-8690*c x y-8690*(if G.V x y a b then 0 else 1)

omit [Fintype X] [Fintype Y] in
lemma one (z : Sample n X Y) (i : Fin n) :
    scoreAt G S (tariff G c) T i z =
      (0.99999-8690*c (z i).1 (z i).2)*given G S T z -
        8690*(given G S T z-given G S (insert i T) z) := by
  simp only [scoreAt,given,tariff,Independent.all_insert,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : Independent.AllAt (copies n G) T z u v <;>
    by_cases e : G.V (z i).1 (z i).2 (u i) (v i) <;> simp [h,e,copies]
  ring

def limit : ℝ := 1/262144^3+1/262144^4

lemma slot (ht : G.total ≠ 0) (hc : ∀ x y, 0 ≤ c x y) (r : GapFormal.avg G c ≤ limit) (i : Fin n) :
    0.99999*survive G S T-8690*limit-8690*(survive G S T-survive G S (insert i T)) ≤
      expect G (scoreAt G S (tariff G c) T i) := by
  have e : expect G (fun z => c (z i).1 (z i).2) ≤ limit := by
    rw [← resample G ht i]
    simp only [Function.update_self,expect_const G ht]
    exact r
  rw [show scoreAt G S (tariff G c) T i = _ from funext (fun z => one S T (G:=G) (c:=c) z i)]
  rw [expect_sub,expect_scale,expect_sub]
  refine sub_le_sub ?_ le_rfl
  refine le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left e (by norm_num))) ?_
  change 0.99999*expect G (given G S T) - _ ≤ _
  rw [← expect_scale,← expect_scale,← expect_sub]
  apply expect_mono
  intro z
  linarith only [mul_le_mul_of_nonneg_left (given_interval G S T z).2 (hc (z i).1 (z i).2)]

end MIPStar.GapFormal.HalfGap.Early
end

/-! Averaging fixed sets and applying the half-way recurrence on 16,934 slots. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Early
open ScalePrice Signal Finset
open scoped Classical MatrixOrder
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {n j : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} (S : GapFormal.Play n X Y A B ι κ)
  (T : Finset (Fin n)) {c : X → Y → ℝ} {p : ℝ}
variable [Nonempty X] [Nonempty Y] (ht : G.total ≠ 0) (cmp : Comparison G)
    (hc : ∀ x y, 0 ≤ c x y) (r : GapFormal.avg G c ≤ limit) (h : UnitCost G (tariff G c) 8690)
include ht cmp hc r h

lemma at_set (hp : 0 < p) (hj : T.card = j) :
    ((n:ℝ)-j)*(0.99999*survive G S T-8690*limit)-
      8690*(∑ i ∈ Tᶜ, (survive G S T-survive G S (insert i T))) ≤
        8690*budget p (survive G S T) := by
  have e := sum_le_sum (s:=Tᶜ) fun i _ => slot S T ht hc r i
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,compl_size hj,← mul_sum] at e
  refine e.trans ?_
  refine le_trans (le_of_eq (expect_finite G Tᶜ (fun i => scoreAt G S (tariff G c) T i)).symm) ?_
  exact fixed S T ht cmp hp h

theorem by_layer (hj : j < n) (hp : 0 < chances G S j) :
    ((n:ℝ)-j)*(0.99999*chances G S j-8690*limit)-
      8690*(((n:ℝ)-j)*(chances G S j-chances G S (j+1))) ≤
        8690*(2*(-chances G S j*Real.log (chances G S j))) := by
  have e := layer_mono (j:=j) fun t s => at_set S t ht cmp hc r h hp s
  unfold budget at e
  rw [layer_sub,layer_scale,layer_sub,layer_scale,layer_const hj.le,layer_scale,layer_drop hj,
    layer_scale,layer_scale,layer_sub,layer_const hj.le,layer_scale] at e
  exact e.trans_eq (by unfold chances; ring)

theorem repeated : (G.pow 16934).qValue ≤ 1-0.38562 := by
  apply Game.qValue_le _ (by norm_num)
  intro ι κ _ _ _ _ S
  rw [← chances_all,show (1:ℝ)-0.38562=0.61438 by norm_num]
  refine (Connes.Dinur.HalfGap.intermediate (chances_zero S ht)
    ((chances_mono S G).antitoneOn _) ?_).le
  intro k hk a
  have z : k < 16934 := by omega
  have u : 0 < 16934-(k:ℝ) := sub_pos.mpr (by exact_mod_cast z)
  have t := by_layer S ht cmp hc r h z (by linarith)
  unfold limit at t
  norm_num only [Nat.cast_ofNat] at t
  let b := 2*(-chances G S k*Real.log (chances G S k))
  refine ⟨b/(16934-k),?_,(mul_div_cancel₀ b u.ne').le⟩
  apply le_of_mul_le_mul_left _ u
  rw [mul_left_comm (16934-(k:ℝ)) 8690]
  simp only [mul_add,mul_div_cancel₀ _ u.ne']
  unfold b
  linarith only [t]

end MIPStar.GapFormal.HalfGap.Early
end

/-! The two marginal squared norms have the same integral as the exposed mass. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Early
open ScalePrice (UnitCost value)
open Signal Image Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin Matrix
open scoped MatrixOrder Kronecker
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {X Y A B ι κ J : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} {price : J → Penalty} {c : X → Y → ℝ}

def moment (S : Exposure G price ι κ) (x : X) (y : Y) :=
  (N₂ (S.u x)+N₂ (S.v y))/2

lemma mass (S : Exposure G price ι κ) :
    GapFormal.avg G (moment S) = GapFormal.avg G (fun x y => N₂ (S.z x y)) := by
  have a := reaverage_left G (fun x y => N₂ (S.z x y))
  have b := reaverage_right G (fun x y => N₂ (S.z x y))
  simp only [← S.norm_v] at a
  simp only [← S.norm_u] at b
  unfold moment GapFormal.avg at *
  simp only [← mul_div_assoc,mul_add,sum_add_distrib,← sum_div]
  linarith only [a,b]

def Estimate (G : Game X Y A B) (price : J → Penalty) (c : X → Y → ℝ) : Prop :=
  ∀ (U K : Type) [Fintype U] [Fintype K] [DecidableEq U] [DecidableEq K]
    (S : Exposure G price U K), Separate S →
    0.99999*GapFormal.avg G (moment S) ≤
      8690*(GapFormal.avg G (fun x y => Signal.loss S x y + c x y*N₂ (S.z x y)) + GapFormal.avg G S.D)

theorem unit [Nonempty A] [Nonempty B] [Fintype J] (e : Estimate G price c) :
    UnitCost G (tariff G c) 8690 := by
  intro U K _ _ _ _ ψ M N f g hf hg hM hN
  obtain ⟨L⟩ := refinement price M f (leftLaw G) (left_nn G)
    (fun _ => posterior_total _) hf hM
  obtain ⟨R⟩ := refinement price N g (rightLaw G) (right_nn G)
    (fun _ => posterior_total _) hg hN
  let S := expose L R ψ
  have hL (x y) : Signal.loss S x y =
      ∑ u, ∑ w, if G.V x y u w then 0 else BridgeJoin.pair ψ (f x u) (g y w) := by
    have inv (b : Bool) (x : ℝ) : (if !b then x else 0) = (if b then 0 else x) := by
      cases b <;> rfl
    change event ((expose L R ψ).z x y) (L.P x).toProjectors (R.P y).toProjectors
      (reject G x y) = _
    simp only [event,reject,expose_law,inv]
  have hz (x y) : ∑ u, ∑ w, BridgeJoin.pair ψ (f x u) (g y w) = N₂ (S.z x y) := by
    simp only [← BridgeJoin.pair_sum_r,← BridgeJoin.pair_sum_l,hM,hN]
    change _ = N₂ ((L.V x ⊗ₖ R.V y) *ᵥ ψ)
    rw [sq_factor,L.exact_gram,R.exact_gram]
  have he := e _ _ S (separate L R ψ)
  rw [mass,expose_cost L R ψ] at he
  have t : value G (tariff G c) ψ f g = 0.99999*GapFormal.avg G (fun x y => N₂ (S.z x y)) -
      8690*GapFormal.avg G (fun x y => Signal.loss S x y + c x y*N₂ (S.z x y)) := by
    rw [value,← avg_scale,← avg_scale,← avg_sub]
    congr 1
    funext x y
    simp only [hL,← hz,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib,mul_add]
    refine
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    unfold tariff
    split <;> ring
  rw [t]
  linarith only [he]

end MIPStar.GapFormal.HalfGap.Early
end
