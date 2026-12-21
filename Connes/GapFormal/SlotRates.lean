import Connes.GapFormal.SlotSame

/-! costfirst.tex. The seed-based summaries agree for all witnesses of a prompt pair (sec:intermediate). -/
noncomputable section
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
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)

/-- Pair of answer maps into the common triple alphabet. -/
abbrev Test (F : Type) := (Answer F → Triple F) × (Answer F → Triple F)

/-- Comparison maps determined by the shared data and line parameters. -/
def compareAt (s : Shared F) (x y : F) (m n : Mode) : Test F :=
  (summary r e c false (bit d s.1.1) (bit d s.1.2) s.2 x m n,
    summary r e c true (bit d s.1.1) (bit d s.1.2) s.2 y n m)

/-- Rank condition on the two modes and directions at a seed. -/
def keep (s : Seed F) :=
  includePair (raw s.2.1) (raw s.2.2) (play d s.2.1.1) (play d s.2.2.1)
/-- Comparison before checking the direction ranks. -/
def idealTest (s : Seed F) :=
  compareAt r e c d s.1 s.2.1.2.2.1 s.2.2.2.2.1 (play d s.2.1.1) (play d s.2.2.1)
/-- Use the trivial comparison on exceptional rank pairs. -/
def actual (s : Seed F) : Test F :=
  if keep d s then idealTest r e c d s else 0

/-- The required visible fields determine the comparison for every retained pair. -/
lemma same_test {s t : Shared F} {v w x y : Private F}
    (h : Shown d s t v x) (k : Shown d s t w y)
    (i : includePair (raw v) (raw w) (play d v.1) (play d w.1)) :
    compareAt r e c d s v.2.2.1 w.2.2.1 (play d v.1) (play d w.1) =
    compareAt r e c d t x.2.2.1 y.2.2.1 (play d v.1) (play d w.1) := by
  cases a : play d v.1 <;> cases b : play d w.1 <;> try rfl
  all_goals rw [a,b] at i
  · obtain ⟨m,n⟩ := h.lines k a b i
    rw [m,n]
    rfl
  · obtain ⟨u,l,m,n⟩ := h.aligned k a b i
    unfold compareAt
    rw [u,l,m,n]
    rfl
  · obtain ⟨u,l,m,n⟩ := k.aligned h b a i
    unfold compareAt
    rw [u,l,m,n]
    rfl
  · unfold compareAt
    rw [(h.full a).2]
    rfl
  · unfold compareAt
    rw [(k.full b).2]
    rfl

/-- The actual comparison depends only on the two visible questions. -/
theorem stable (s t : Seed F)
    (a : ask d false s = ask d false t) (b : ask d true s = ask d true t) :
    actual r e c d s = actual r e c d t := by
  have h := on_screen d (s:=s.1) (t:=t.1) (v:=s.2.1) (x:=t.2.1) a
  have k := on_screen d (s:=s.1) (t:=t.1) (v:=s.2.2) (x:=t.2.2) b
  have p : keep d s = keep d t := by rw [keep,keep,h.direction,k.direction,h.pilot,k.pilot]
  unfold actual
  by_cases i : keep d s
  · rw [if_pos i,if_pos (p ▸ i),idealTest,idealTest,← h.pilot,← k.pilot]
    exact same_test r e c d h k i
  simp [← p,i]

/-! A legitimate finite comparison on visible questions, including null cells (sec:intermediate). -/

/-- Produce the two visible questions at a seed. -/
def pair (s : Seed F) := (ask d false s,ask d true s)
/-- Distribution of visible pairs induced by the uniform seed. -/
def law := (U (Seed F)).map (pair d)
/-- Use any seed producing the prompt pair and a trivial test off support. -/
def visible (x y : Prompt F) : Test F :=
  if h : ∃ s, pair d s = (x,y) then actual r e c d h.choose else 0

/-- The visible comparison agrees with the test at every generating seed. -/
lemma visible_at (s : Seed F) :
    visible r e c d (ask d false s) (ask d true s) = actual r e c d s := by
  have h : ∃ t, pair d t = (ask d false s,ask d true s) := ⟨s,rfl⟩
  rw [visible,dif_pos h]
  exact stable r e c d _ _ (congrArg Prod.fst h.choose_spec) (congrArg Prod.snd h.choose_spec)

/-- Verify equality of the two visible answer summaries. -/
def cell (x y : Prompt F) (a b : Answer F) :=
  decide ((visible r e c d x y).1 a = (visible r e c d x y).2 b)

/-- One-slot game on the physical question and answer alphabets. -/
def game : Game (Prompt F) (Prompt F) (Answer F) (Answer F) where
  w x y := (law d).w (x,y)
  w_nonneg _ _ := (law d).pos _
  V := cell r e c d

/-- The visible verifier is a comparison game. -/
theorem comparison : Comparison (game r e c d) :=
  ⟨Triple F,inferInstance,(fun x y => (visible r e c d x y).1),
    (fun x y => (visible r e c d x y).2),fun _ _ _ _ => decide_eq_true_iff⟩

/-- Its question weights sum to one. -/
lemma total : (game r e c d).total = 1 := by
  have h := (law d).total
  rw [Fintype.sum_prod_type] at h
  exact h

/-- Compute game expectation by averaging over the original seed. -/
theorem draw (v : Prompt F → Prompt F → ℝ) :
    avg (game r e c d) v =
    (U (Seed F)).E fun s => v (ask d false s) (ask d true s) := by
  have h : (law d).E (fun p => v p.1 p.2) = _ :=
    Draw.map_E (U (Seed F)) (pair d) (fun p => v p.1 p.2)
  simp only [avg,Game.μ,total,div_one]
  rw [Draw.E,Fintype.sum_prod_type] at h
  exact h

end

/-! A common private tape for all unused aliases on a side (sec:intermediate). -/
section
local notation "Dirs" => (U (Bearing F))
local notation "Pts" => (U (V F))
local notation "Pk" => (U (Packet F))
local notation "Pairs" => (U (First.Pair F))
local notation "Wts" => (U (First.Weight F))
local notation "Coin" => (U Bool)

section

/-- Unused local flag, data and padding fields. -/
abbrev Spare (F : Type) := F × Geo F × Pad F
/-- Common private choices for all possible modes on one side. -/
abbrev Tape (F : Type) := Alias × Spare F × V F

/-- Reorder the local fields into pilot, spare fields and line data. -/
def arrange : (F × Spare F × Bearing F) ≃ Private F where
  toFun z := (z.1,(z.2.2.1,z.2.1.1),z.2.2.2,z.2.1.2)
  invFun z := (z.1,(z.2.1.2,z.2.2.2),z.2.1.1,z.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (d : Control F)

/-- Reconstruct a private seed using the active mode and line parameters. -/
def chosen (a : Tape F) (m : Mode) (b : Bearing F) :=
  arrange (castMode d a.1 m,a.2.1,if m = .line then b.1 else a.2.2,b.2)

/-- Replacing an irrelevant direction leaves its uniform law unchanged. -/
lemma dummy (m : Mode) (f : Bearing F → ℝ) :
    (Pts).E (fun u => (Dirs).E fun b =>
      f (if m = .line then b.1 else u,b.2)) = (Dirs).E f := by
  by_cases k : m = .line
  · simp only [if_pos k,Draw.const]
  simp only [if_neg k,Wire.uniform_prod (X:=V F) (Y:=F),Draw.const]

/-- Factor the private law into the fixed choices, mode and line data. -/
theorem tape (f : Private F → ℝ) :
    (U (Private F)).E f =
    (U (Tape F)).E (fun a => lot.E fun m => (Dirs).E fun b => f (chosen d a m b)) := by
  rw [← Wire.uniform_equiv arrange f,Wire.uniform_prod,pilots d,Wire.uniform_prod
    (X:=Alias) (Y:=Spare F × V F)]
  refine Draw.cong _ fun a => ?_
  rw [Wire.uniform_prod (X:=Spare F) (Y:=V F)]
  simp only [Wire.uniform_prod (X:=Spare F) (Y:=Bearing F)]
  rw [Draw.flip lot]
  refine Draw.cong _ fun t => ?_
  rw [Draw.flip (Pts) lot]
  refine Draw.cong _ fun m => ?_
  exact (dummy m (fun b => f (arrange (castMode d a m,t,b)))).symm

end

/-! Separate all aliases and unused fields before choosing the tests (sec:intermediate). -/

/-- Unused flag bits and private choices held fixed in the soundness argument. -/
abbrev Fixed (F : Type) := (High × High) × Tape F × Tape F
/-- The two active bits and shared prompt data. -/
abbrev Situ (F : Type) := Bool × Bool × Geo F
/-- A chosen mode together with a line direction and parameter. -/
abbrev Pick (F : Type) := Mode × Bearing F
/-- Independent mode and uniform line data. -/
def picks (F : Type) [Field F] [Fintype F] := lot.product (U (Bearing F))

variable (d : Control F)

/-- Rebuild shared data from the active bits and their remaining bits. -/
def common (h : High × High) (z : Situ F) : Shared F :=
  ((castBit d h.1 z.1,castBit d h.2 z.2.1),z.2.2)

/-- Reconstruct a full seed from the factored data and two local choices. -/
def build (g : Fixed F) (z : Situ F) (x y : Pick F) : Seed F :=
  (common d g.1 z, chosen d g.2.1 x.1 x.2, chosen d g.2.2 y.1 y.2)

/-- Disintegrate the uniform common fields over the flag bits. -/
lemma shared_E (f : Shared F → ℝ) :
    (U (Shared F)).E f =
      (U (High × High)).E fun h => (U (Situ F)).E fun z => f (common d h z) := by
  rw [Wire.uniform_prod,Wire.uniform_prod (X:=F) (Y:=F),
    Wire.uniform_prod (X:=High) (Y:=High)]
  simp only [flags d,Wire.uniform_prod (X:=Bool) (Y:=Bool × Geo F),
    Wire.uniform_prod (X:=Bool) (Y:=Geo F)]
  exact Draw.cong _ fun _ => Draw.flip ..

/-- Factor the two independent private fields by the chosen modes. -/
lemma both_E (f : Private F × Private F → ℝ) :
    (U (Private F × Private F)).E f =
    (U (Tape F × Tape F)).E fun a => (picks F).E fun x => (picks F).E fun y =>
      f (chosen d a.1 x.1 x.2,chosen d a.2 y.1 y.2) := by
  rw [Wire.uniform_prod,Wire.uniform_prod (X:=Tape F) (Y:=Tape F)]
  have k (v : Private F → ℝ) :
      (U (Private F)).E v = (U (Tape F)).E fun a => (picks F).E fun x =>
        v (chosen d a x.1 x.2) := by simp only [tape d,picks,Draw.product_E]
  simp only [k]
  exact Draw.cong _ fun _ => Draw.flip ..

/-- Disintegrate the full seed law for the pilot average. -/
theorem seed_E (f : Seed F → ℝ) :
    (U (Seed F)).E f =
    (U (Fixed F)).E fun g => (U (Situ F)).E fun z =>
      (picks F).E fun x => (picks F).E fun y => f (build d g z x y) := by
  rw [Wire.uniform_prod,shared_E d,
    Wire.uniform_prod (X:=High × High) (Y:=Tape F × Tape F)]
  simp only [both_E d]
  exact Draw.cong _ fun _ => Draw.flip ..

end

/-! Rank gating costs only the probability of the deleted comparisons (sec:intermediate). -/
section
open Connes.Dinur Connes.Dinur.Bridge
open BridgeJoin (event event_nn event_le reject sq_nonnegative)
local notation "N₂" => BridgeJoin.sq

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Dirs" => (U (Bearing F))
local notation "Pts" => (U (V F))
local notation "Pk" => (U (Packet F))
local notation "Pairs" => (U (First.Pair F))
local notation "Wts" => (U (First.Weight F))
local notation "Coin" => (U Bool)

section

/-- Projective measurements indexed by visible questions. -/
abbrev Raw (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] :=
  Prompt F → Projectors (Answer F) ι
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)
variable (u : ι × κ → ℂ) (M : Raw F ι) (N : Raw F κ)

/-- Disagreement of a specified pair of summaries under the visible measurements. -/
def risk (s : Seed F) (t : Test F) :=
  err u (M (ask d false s)) (N (ask d true s)) (fun _ => true) (fun _ => true) t.1 t.2

/-- Unrestricted comparison cost before rank checks. -/
def idealLoss (s : Seed F) := risk d u M N s (idealTest r e c d s)
/-- Physical comparison cost after rank checks. -/
def realLoss (s : Seed F) := risk d u M N s (actual r e c d s)

/-- The game loss is the expected physical comparison cost. -/
theorem loss_eq :
    GapFormal.loss (game r e c d) M N u = (U (Seed F)).E (realLoss r e c d u M N) := by
  rw [GapFormal.loss,draw]
  refine Draw.cong _ fun s => ?_
  rw [realLoss,risk,plain]
  congr 1
  funext a b
  simp only [reject,game,cell,visible_at]
  by_cases k : (actual r e c d s).1 a = (actual r e c d s).2 b <;> simp [k]

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- A pair with independent projected directions passes every relevant rank check. -/
lemma eligible {x y : V F} (h : independent x y) (m n : Mode) : includePair x y m n := by
  have v : regular y := fun k => h.2 ⟨0,k.trans (zero_smul _ _).symm⟩
  cases m <;> cases n <;> first | exact h | exact h.1 | exact v | trivial

/-- The omitted comparisons cost at most the mass of the rank exceptions. -/
lemma gated (s : Seed F) : idealLoss r e c d u M N s ≤ realLoss r e c d u M N s+
    Stage.tag (¬independent (raw s.2.1) (raw s.2.2))*N₂ u := by
  by_cases k : independent (raw s.2.1) (raw s.2.2)
  · have i : keep d s := eligible k _ _
    simp only [idealLoss,realLoss,actual,if_pos i,Stage.tag,not_true_eq_false,k,
      ite_false,zero_mul,add_zero,le_refl]
  rw [Stage.tag,if_pos k,one_mul]
  exact le_add_of_nonneg_of_le (err_nn ..) (event_le ..)

end

/-! Transfer the ideal one-slot gap to the actual game (sec:intermediate). -/

/-- The private direction is uniform. -/
lemma raw_E (f : V F → ℝ) :
    (U (Private F)).E (fun v => f (raw v)) = (Pts).E f := by
  rw [← Wire.uniform_equiv arrange (fun v => f (raw v)),Wire.uniform_prod]
  simp only [Wire.uniform_prod (X:=Spare F) (Y:=Bearing F),
    Wire.uniform_prod (X:=V F) (Y:=F),raw,arrange,Equiv.coe_fn_mk,Draw.const]

/-- The two directions extracted from the seed are independent and uniform. -/
lemma two_raw (f : V F → V F → ℝ) :
    (U (Seed F)).E (fun s => f (raw s.2.1) (raw s.2.2)) =
    (Pts).E (fun x => (Pts).E (f x)) := by
  rw [Wire.uniform_prod]
  dsimp only
  rw [Draw.const,Wire.uniform_prod]
  simp only [raw_E]
  exact raw_E (fun x => (Pts).E (f x))

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)
variable (u : ι × κ → ℂ) (M : Raw F ι) (N : Raw F κ)

/-- Deduct the rank exceptions to obtain the physical gap of one over 14500. -/
theorem remove (q : Fintype.card F = 2^18)
    (h : 999/1000*N₂ u ≤ 14400*(U (Seed F)).E (idealLoss r e c d u M N)) :
    1/14500*N₂ u ≤ GapFormal.loss (game r e c d) M N u := by
  have a := (U (Seed F)).mono (gated r e c d u M N)
  rw [Draw.add,Draw.scale',two_raw (fun x y => Stage.tag (¬independent x y)),
    ← loss_eq] at a
  have b := mul_le_mul_of_nonneg_right (parallel_bound q) (sq_nonnegative u)
  unfold tiny thin at b
  linarith only [a,b,h,sq_nonnegative u]

end

/-! Display maps for all three active modes on a fixed alias tape (sec:intermediate). -/
section
local notation "Dirs" => (U (Bearing F))
local notation "Pts" => (U (V F))
local notation "Pk" => (U (Packet F))
local notation "Pairs" => (U (First.Pair F))
local notation "Wts" => (U (First.Weight F))
local notation "Coin" => (U Bool)

variable (d : Control F) (i : Side) (h : High × High) (a : Tape F)

/-- Visible line prompt with the private unused fields fixed. -/
def lineAt (t : Bool) (x : Addr F) (l : Lines F) : Prompt F :=
  (castMode d a.1 .line,(l.2,castBit d h.1 t),
    single t x l.1 a.2.1.2.1,a.2.1.2.2)
/-- Visible full transcript prompt with the unused fields fixed. -/
def fullAt (t : Bool) (p : First.Pair F) (w : First.Weight F) (z : Packet F) : Prompt F :=
  (castMode d a.1 .full,(a.2.2,castBit d h.2 (facing i t)),(p,w,z),a.2.1.2.2)
/-- Visible prefix prompt revealing only earlier challenge coordinates. -/
def priorAt (t : Bool) (p : First.Pair F) (w : First.Weight F)
    (j : Step) (x : Past F j) : Prompt F :=
  (castMode d a.1 (.prior j),(a.2.2,castBit d h.2 (facing (!i) t)),
    masked j p w x a.2.1.2.1,a.2.1.2.2)

/-- Display the fields for a chosen mode and local line draw. -/
def display (z : Situ F) (m : Mode) (b : Bearing F) :=
  showTo d (common d h z) (chosen d a m b)

omit [Fintype F]
/-- Applying the same orientation switch twice restores the original bit. -/
lemma twice (t : Bool) : facing i (facing i t) = t := by cases i <;> simp [facing]

/-- Identify the displayed line prompt with the line through the shared point. -/
lemma line_display (z : Situ F) (b : Bearing F) :
    display d h a z .line b =
    lineAt d h a z.1 (key z.1 z.2.2.1) (through z.2.2.2.2.1 b) := by
  simp only [display,showTo,chosen,common,arrange,Equiv.coe_fn_mk,flag,cover,play_cast,
    bit_cast,raw,bearing,fill,tail,lineAt]
  rfl

/-- Identify the displayed full prompt with the shared transcript data. -/
lemma full_display (z : Situ F) (b : Bearing F) :
    display d h a z .full b = fullAt d i h a (facing i z.2.1) z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  simp [display,showTo,chosen,common,arrange,flag,cover,play_cast,raw,tail,fullAt,twice]

/-- Identify the displayed prefix prompt with the specified challenge prefix. -/
lemma prior_display (z : Situ F) (j : Step) (b : Bearing F) :
    display d h a z (.prior j) b =
    priorAt d i h a (facing (!i) z.2.1) z.2.2.1 z.2.2.2.1 j (past j z.2.2.2.2.1) := by
  simp [display,showTo,chosen,common,arrange,flag,cover,play_cast,raw,fill,tail,priorAt,twice]

end

/-! Retain six ordered pairs of modes with exact coefficients (sec:intermediate). -/

/-- Weighted contribution of the six ordered pairs of active modes. -/
def six (f : Mode → Mode → ℝ) :=
  lineRate^2*f .line .line+lineRate*fullRate*(f .line .full+f .full .line)+
  fullRate^2*f .full .full+prefixRate*fullRate*((U Step).E (fun j => f (.prior j) .full)+
  (U Step).E (fun j => f .full (.prior j)))

/-- The full pilot law covers the six selected comparisons. -/
lemma retain (f : Mode → Mode → ℝ) (h : ∀ x y, 0 ≤ f x y) :
    six f ≤ lot.E fun x => lot.E (f x) := by
  have k (x : Mode) :
      lineRate*f x .line+fullRate*f x .full+
        prefixRate*(U Step).E (fun j => f x (.prior j)) ≤ lot.E (f x) := by
    rw [lot_E]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num [passRate]) (h _ _))
  have d (x : Mode) : 0 ≤ (U Step).E (fun j => f x (.prior j)) :=
    Draw.nn _ fun _ => h _ _
  have j (x : Mode) : fullRate*f x .full ≤ lot.E (f x) := by
    have a := k x
    unfold lineRate fullRate prefixRate at *
    linarith only [a,h x .line,d x]
  have t := (U Step).mono fun i => j (.prior i)
  rw [Draw.scale] at t
  have u : 0 ≤ lot.E (f .skip) := Draw.nn _ (h _)
  rw [lot_E]
  unfold six
  have a := k .line
  have b := k .full
  unfold lineRate fullRate prefixRate passRate at *
  linarith only [a,b,u,t,d .line]

/-- Exchange the six weighted comparisons with another finite expectation. -/
theorem six_E [Fintype Z] (μ : Draw Z) (f : Z → Mode → Mode → ℝ) :
    μ.E (fun z => six (f z)) = six (fun x y => μ.E fun z => f z x y) := by
  simp only [six,Draw.add,Draw.scale]
  rw [Draw.flip μ (U Step),Draw.flip μ (U Step)]

end MIPStar.GapFormal.ScalePrice.First.Slot
