import Connes.GapFormal.PassCollapse
import Connes.GapFormal.TileBound

/-! sec:packed. Fields read from the two players' fine answers. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Panel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open Passage
open Incidence (Pairing Design Label)

section

/-- Joint, square, reference and data readouts for one old side. The last two are read from
opposite prompts. Prefix and block words may have padding. -/
structure Face (Q V I C A B : Type) [AddCommGroup V] extends Tags Q V I A B where
  spin : A → V
  twin : B → Q × V
  report : V → I → C

/-- Squared losses for the joint, mirror and reference tests. The last two coordinates sum the
costs across all three blocks. -/
structure Charges where
  data : ℝ
  mirror : ℝ
  joint : ℝ
  spin : ℝ

/-- Combined root payment for data, mirror and block comparisons. -/
def Charges.total (x : Charges) :=
  (1+√2)*√x.data + (3*√x.mirror + 2*√x.joint + √2*√x.spin)

variable {Q V I C A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Face Q V I C A B) (J X : Projectors A ι) (D M : Projectors B ι)
    (R : Fin 3 → Projectors B ι) (v : ι → ℂ)

/-- Compare the joint label to its mirror reading. -/
def testM (a : A) (b : B) := mismatch (T.label a) (T.twin b)
/-- Compare the restricted joint outcome to a reference. -/
def testJ (i : Fin 3) (a : A) (b : B) := checkJ T.scheme i (T.label a) (T.twin b)
/-- Compare the spin block with its reference block. -/
def testX (i : Fin 3) (a : A) (b : B) := checkX T.scheme i (T.spin a) (T.twin b)
/-- Test the joint readout against the data measurement. -/
def testD := Travel.compare T.toTags

/-- Record the four physical comparison costs. -/
def fees : Charges where
  data := risk J D v (testD T)
  mirror := risk J M v (testM T)
  joint := ∑ i, risk J (R i) v (testJ T i)
  spin := ∑ i, risk X (R i) v (testX T i)

variable {J X D M R}

omit [Fintype I] in
/-- Identify the abstract recovery payment with the four physical costs. -/
lemma statement (hm : Apart J M) (hr : ∀ i, Apart J (R i)) (gr : ∀ i, Apart X (R i)) :
    Travel.bill T.toTags J (group X T.spin) D v (group M T.twin)
      (fun i => group (R i) T.twin) = (fees T J X D M R v).total := by
  simp only [Travel.bill,Travel.price,refsJ,refsX,readout v hm,readout v (hr _),
    readout v (gr _)]
  rfl

end

/-! sec:packed. One local fee in either orientation. -/
section
variable {Q V I C A B ι κ τ : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (l : Actor ι τ) (r : Actor κ τ)
    (T : Face Q V I C A B) (J X : Projectors A ι) (D M : Projectors B κ)
    (R : Fin 3 → Projectors B κ) (v : τ → ℂ)

/-- Record local comparison costs on two commuting factors. -/
def side := fees T (pvm l J) (pvm l X) (pvm r D) (pvm r M) (fun i => pvm r (R i)) v

omit [Fintype I] in
/-- Bound the averaged recovery penalty by the combined local price. -/
lemma bound (h : Opposite l r) :
    √((U V).E (Passage.charge T.toTags (pvm r D) v (pvm l J) (pvm l (group X T.spin)))) ≤
      (side l r T J X D M R v).total := by
  have a := split_sides l r J M h
  have b := split_sides l r X M h
  have c := fun i => split_sides l r J (R i) h
  have d := fun i => split_sides l r X (R i) h
  rw [← lift_group,side,← statement T v a c d]
  exact Travel.recover T.toTags v (split_sides l r J D h)
    ((split_sides l r X D h).coarseL T.spin) (a.coarseR T.twin)
    (b.coarsen T.spin T.twin) (fun i => (c i).coarseR T.twin)
    (fun i => (d i).coarsen T.spin T.twin)

variable (u : ι × κ → ℂ) (w : κ × ι → ℂ)
/-- Compute the four charges in the original player order. -/
def normal : Charges where
  data := event u J D (testD T)
  mirror := event u J M (testM T)
  joint := ∑ i, event u J (R i) (testJ T i)
  spin := ∑ i, event u X (R i) (testX T i)

/-- Compute the charges with the two roles exchanged. -/
def inverse : Charges where
  data := event w D J (fun b a => testD T a b)
  mirror := event w M J (fun b a => testM T a b)
  joint := ∑ i, event w (R i) J (fun b a => testJ T i a b)
  spin := ∑ i, event w (R i) X (fun b a => testX T i a b)

omit [Fintype Q] [Fintype V] [Fintype I] in
/-- Identify the left-to-right lifted costs with the original events. -/
lemma normal_eq :
    side (left κ) (right ι) T J X D M R u = normal T J X D M R u := by
  simp only [side,fees,played,normal]

omit [Fintype Q] [Fintype V] [Fintype I] in
/-- Identify the right-to-left lifted costs with the reversed events. -/
lemma inverse_eq :
    side (right κ) (left ι) T J X D M R w = inverse T J X D M R w := by
  simp only [side,fees,played_rev,inverse]

end

/-! sec:packed. The merged 11 test and the two old sides. -/
section
variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
    (Zed : Board Label A B ι κ) (v : ι × κ → ℂ)
    (J : Projectors A ι) (L : Projectors B κ)
    (M : Projectors B κ) (N : Projectors A ι)
    (R : Fin 3 → Projectors B κ) (H : Fin 3 → Projectors A ι)
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)

/-- Read the seed and spin components of an answer. -/
def word (a : A) := (S.seed a,T.spin a)
/-- Test both summaries and both seeds in cell eleven. -/
def test11 := Passage.disagree T.toTags S.toTags T.report S.report

/-- Cost of the merged comparison in the first cell. -/
def score := event v Zed.row1 Zed.col1 (test11 T S)
/-- Recovery charges for the first player. -/
def localA := normal T J Zed.row2 Zed.col1 M R v
/-- Recovery charges for the opposite player. -/
def localB := inverse S L Zed.col2 Zed.row1 N H v
/-- Averaged comparison after recovering both old measurements. -/
def old := averaged T.toTags S.toTags T.report S.report
  (pvm lft Zed.row1) v (pvm lft J) (pvm rgt L)
  (pvm lft (group Zed.row2 T.spin)) (pvm rgt (group Zed.col2 S.spin))

/-- Pay for the recovered comparison from the merged and two local prices. -/
lemma cross :
    √(old T S Zed v J L) ≤ 2*√(score T S Zed v) +
    (localA T Zed v J M R).total + (localB S Zed v L N H).total := by
  have a := Actor.apart (ι:=ι) (κ:=κ)
  have b := Actor.opp _ _ a
  let X := group Zed.row2 T.spin
  let Y := group Zed.col2 S.spin
  have w := averaged_le T.toTags S.toTags T.report S.report v
    (split_sides _ _ Zed.row1 Zed.col1 a) (split_sides _ _ J Zed.col1 a)
    (split_sides _ _ X Zed.col1 a) (split_sides _ _ L Zed.row1 b)
    (split_sides _ _ Y Zed.row1 b) (split_sides _ _ J L a)
    (split_sides _ _ J Y a) (split_sides _ _ X L a) (split_sides _ _ X Y a)
  have p := bound _ _ T J Zed.row2 Zed.col1 M R v a
  have q := bound _ _ S L Zed.col2 Zed.row1 N H v b
  rw [normal_eq] at p
  rw [inverse_eq] at q
  rw [Passage.merged,played] at w
  exact w.trans (add_le_add (add_le_add le_rfl p) q)

/-! sec:packed. The recovered branch movement is precisely the square Fourier cost. -/
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V) (d : Fiber P.twist T.ask T.scheme)
    (e : Fiber P.twist S.ask S.scheme) {δ : ℝ}

/-- Fourier price of moving the two projected arrays. -/
def blade := Tile.budget G P (word T S) (word S T) Zed v

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq I] [DecidableEq O] [DecidableEq C] in
/-- Identify the data vector with the first seed array. -/
lemma to_first :
    dataVector S.toTags (pvm lft Zed.row1) v = Tile.basisL (word T S) Zed v := by
  funext j
  change (group (pvm lft Zed.row1) S.seed).E j *ᵥ v = _
  rw [lift_group]
  rfl

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq I] [DecidableEq O] [DecidableEq C] [Fintype F] in
/-- Identify the translated seed projection with the Fourier branch. -/
lemma to_branch :
    shiftedBranch T.toTags (group Zed.row2 T.spin) (group Zed.col2 S.spin)
      P.twist v Zed.col1 = fun r s => Tile.branch (word T S) (word S T) Zed v P s r := by
  funext r s
  simp only [shiftedBranch,shiftedVector,move,obs_group]
  rfl

include d e in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Use the Fourier cost and recovered comparison to pay for the old gap. -/
lemma price (h : Prior T.ask S.ask T.report S.report δ) :
    √(δ*N₂ v) ≤ blade T S Zed v G P + √(old T S Zed v J L) := by
  have a := Passage.price_le T.toTags S.toTags T.report S.report J L
    (group Zed.row2 T.spin) (group Zed.col2 S.spin) P.twist d e v Zed.col1 Zed.row1 h
  rw [to_first T S Zed v,to_branch T S Zed v P] at a
  exact a.trans (add_le_add (Tile.fourier (word T S) (word S T) Zed v P G) le_rfl)

include d e in
/-- Bound the old root gap entirely by the physical comparison charges. -/
theorem complete_price (h : Prior T.ask S.ask T.report S.report δ) :
    √(δ*N₂ v) ≤ blade T S Zed v G P + (2*√(score T S Zed v) +
    (localA T Zed v J M R).total + (localB S Zed v L N H).total) :=
  (price T S Zed v J L G P d e h).trans
    (add_le_add le_rfl (cross T S Zed v J L M N R H))

end

/-! sec:packed. Combining the charges by weighted Cauchy. -/
section

/-- A contribution x paid from raw mass w with squared coefficient c. -/
structure Paid (x w c : ℝ) : Prop where
  hw : 0 ≤ w
  hc : 0 ≤ c
  limit : x ≤ √w * √c

namespace Paid
variable {x w c y u d : ℝ}

/-- Combine two weighted Cauchy bounds by addition. -/
lemma plus (a : Paid x w c) (b : Paid y u d) : Paid (x+y) (w+u) (c+d) := by
  refine ⟨add_nonneg a.hw b.hw,add_nonneg a.hc b.hc,?_⟩
  have h := Signal.sum_cs (T:=Bool) (f:=fun i => if i then w else u)
    (g:=fun i => if i then c else d) (h:=fun i => if i then x else y)
    (by rintro (_|_); exact b.hw; exact a.hw)
    (by rintro (_|_); exact b.hc; exact a.hc)
    (by rintro (_|_); exact b.limit; exact a.limit)
  simpa only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] using h

/-- Charge a single root term using a positive weight. -/
lemma single (hw : 0 < w) (hx : 0 ≤ x) {a b : ℝ} (h : a ≤ b) :
    Paid (a*√x) (w*x) (b^2/w) := by
  refine ⟨mul_nonneg hw.le hx,div_nonneg (sq_nonneg _) hw.le,?_⟩
  refine (mul_le_mul_of_nonneg_right (h.trans (le_abs_self b)) (sqrt_nonneg x)).trans ?_
  rw [← sqrt_mul (mul_nonneg hw.le hx),mul_comm w x,mul_assoc,
    mul_div_cancel₀ _ hw.ne',sqrt_mul hx,sqrt_sq_eq_abs,mul_comm]

/-- Close the weighted inequality by bounding the total coefficient. -/
lemma close (a : Paid x w c) {p t : ℝ} (h : √p ≤ x) (k : c ≤ t) : p ≤ w*t := by
  refine (sqrt_le_iff.mp (h.trans a.limit)).2.trans ?_
  rw [mul_pow,sq_sqrt a.hw,sq_sqrt a.hc]
  exact mul_le_mul_of_nonneg_left k a.hw

end Paid

end

/-! sec:packed. Local fee with the four ordered-pair weights. -/
section

namespace Charges

/-- Require all four comparison charges to be nonnegative. -/
def Valid (x : Charges) := 0 ≤ x.data ∧ 0 ≤ x.mirror ∧ 0 ≤ x.joint ∧ 0 ≤ x.spin

/-- Weight the four charges by their ordered prompt multiplicities. -/
def due (x : Charges) (a b c d : ℝ) :=
  a*x.data + (b*x.mirror + c*x.joint + d*x.spin)

/-- Squared coefficient allowance from the four weighted comparisons. -/
def divisor (a b c d : ℝ) :=
  (2415/1000)^2/a + (3^2/b + 2^2/c + (1415/1000)^2/d)

/-- Pay for the combined root price using the given positive weights. -/
lemma paid {x : Charges} (h : Valid x) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Paid x.total (x.due a b c d) (divisor a b c d) := by
  have h₂ : √2 ≤ 1415/1000 := by rw [sqrt_le_iff]; norm_num
  exact (Paid.single ha h.1 (by linarith only [h₂] : 1+√2 ≤ 2415/1000)).plus
    (((Paid.single hb h.2.1 (le_refl 3)).plus
      (Paid.single hc h.2.2.1 (le_refl 2))).plus
      (Paid.single hd h.2.2.2 h₂))

end Charges
variable {Q V I C A B ι κ τ : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (l : Actor ι τ) (r : Actor κ τ)
    (T : Face Q V I C A B) (J X : Projectors A ι) (D M : Projectors B κ)
    (R : Fin 3 → Projectors B κ) (v : τ → ℂ)

omit [Fintype Q] [Fintype V] [Fintype I] in
/-- The physical forward charges are nonnegative. -/
lemma valid_normal (u : ι × κ → ℂ) : (normal T J X D M R u).Valid := by
  simp only [Charges.Valid,normal]
  exact ⟨event_nn _ _ _ _,event_nn _ _ _ _,sum_nonneg fun _ _ => event_nn _ _ _ _,
    sum_nonneg fun _ _ => event_nn _ _ _ _⟩

omit [Fintype Q] [Fintype V] [Fintype I] in
/-- The physical reversed charges are nonnegative. -/
lemma valid_inverse (u : κ × ι → ℂ) : (inverse T J X D M R u).Valid := by
  simp only [Charges.Valid,inverse]
  exact ⟨event_nn _ _ _ _,event_nn _ _ _ _,sum_nonneg fun _ _ => event_nn _ _ _ _,
    sum_nonneg fun _ _ => event_nn _ _ _ _⟩

end

/-! sec:packed. The probability weights of the seven square edges. -/
section

/-- Sum of the seven squared prices divided by their integer weights. -/
def squareDivisor : ℝ :=
  (2935/1000)^2/(33*49) +
  ((2950/1000)^2/(74*49) +
  ((2950/1000)^2/(74*32) +
  ((2950/1000)^2/(74*48) +
  ((2935/1000)^2/(33*48) +
  ((2935/1000)^2/(43*48) +
  ((2935/1000)^2/(43*32)))))))

variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
    (Zed : Board Label A B ι κ) (v : ι × κ → ℂ)
    (J : Projectors A ι) (L : Projectors B κ)
    (M : Projectors B κ) (N : Projectors A ι)
    (R : Fin 3 → Projectors B κ) (H : Fin 3 → Projectors A ι)
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V) (d : Fiber P.twist T.ask T.scheme)
    (e : Fiber P.twist S.ask S.scheme) {δ : ℝ}

/-- Weighted loss on the seven square comparisons. -/
def squareMass :=
  (33*49)*Tile.e12 (word T S) (word S T) Zed v +
  ((74*49)*Tile.e32 G P (word T S) (word S T) Zed v +
  ((74*32)*Tile.e31 G P (word T S) (word S T) Zed v +
  ((74*48)*Tile.e33 G P (word T S) (word S T) Zed v +
  ((33*48)*Tile.e13 (word T S) (word S T) Zed v +
  ((43*48)*Tile.e23 (word T S) (word S T) Zed v +
  ((43*32)*Tile.e21 (word T S) (word S T) Zed v))))))

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq V] [DecidableEq I] [DecidableEq O] [DecidableEq C] in
/-- Apply weighted Cauchy to pay for the Fourier comparison. -/
lemma squarePaid :
    Paid (blade T S Zed v G P) (squareMass T S Zed v G P) squareDivisor := by
  have a12 : 0 ≤ Tile.e12 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b12 := Paid.single (by norm_num : (0:ℝ) < 33*49) a12 (le_refl (2935/1000))
  have a32 : 0 ≤ Tile.e32 G P (word T S) (word S T) Zed v := by
    exact Draw.nn _ (fun _ => event_nn _ _ _ _)
  have b32 := Paid.single (by norm_num : (0:ℝ) < 74*49) a32 (le_refl (2950/1000))
  have a31 : 0 ≤ Tile.e31 G P (word T S) (word S T) Zed v := by
    exact Draw.nn _ (fun _ => event_nn _ _ _ _)
  have b31 := Paid.single (by norm_num : (0:ℝ) < 74*32) a31 (le_refl (2950/1000))
  have a33 : 0 ≤ Tile.e33 G P (word T S) (word S T) Zed v := by
    exact Draw.nn _ (fun _ => event_nn _ _ _ _)
  have b33 := Paid.single (by norm_num : (0:ℝ) < 74*48) a33 (le_refl (2950/1000))
  have a13 : 0 ≤ Tile.e13 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b13 := Paid.single (by norm_num : (0:ℝ) < 33*48) a13 (le_refl (2935/1000))
  have a23 : 0 ≤ Tile.e23 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b23 := Paid.single (by norm_num : (0:ℝ) < 43*48) a23 (le_refl (2935/1000))
  have a21 : 0 ≤ Tile.e21 (word T S) (word S T) Zed v :=
    event_nn _ _ _ _
  have b21 := Paid.single (by norm_num : (0:ℝ) < 43*32) a21 (le_refl (2935/1000))
  simp only [blade,Tile.budget,Tile.payment,BridgePath.bill,zero_add]
  exact b12.plus (b32.plus (b31.plus (b33.plus (b13.plus (b23.plus (b21))))))

end

/-! sec:packed. Total divisor and loss of a fixed panel of prompts. -/

/-- Coefficient allowance for the first player's four charges. -/
def capA := Charges.divisor (54*32) (54*28) (54*11) (43*11)
/-- Coefficient allowance for the second player's four charges. -/
def capB := Charges.divisor (66*33) (66*22) (66*10) (49*10)
/-- Total allowance including the merged comparison and both players. -/
def divisor : ℝ := squareDivisor + (2^2/(33*32) + capA + capB)

/-- Check the strict rational bound on the total allowance. -/
lemma arithmetic : divisor < 4773/65536 := by
  norm_num [divisor,squareDivisor,capA,capB,Charges.divisor]

variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
    (Zed : Board Label A B ι κ) (v : ι × κ → ℂ)
    (J : Projectors A ι) (L : Projectors B κ)
    (M : Projectors B κ) (N : Projectors A ι)
    (R : Fin 3 → Projectors B κ) (H : Fin 3 → Projectors A ι)
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V) (d : Fiber P.twist T.ask T.scheme)
    (e : Fiber P.twist S.ask S.scheme) {δ : ℝ}

/-- Weighted local loss for the first player. -/
def amountA := (localA T Zed v J M R).due (54*32) (54*28) (54*11) (43*11)
/-- Weighted local loss for the second player. -/
def amountB := (localB S Zed v L N H).due (66*33) (66*22) (66*10) (49*10)

/-- Total weighted loss for a fixed family of prompt measurements. -/
def mass := squareMass T S Zed v G P +
  ((33*32)*score T S Zed v + amountA T Zed v J M R + amountB S Zed v L N H)

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Combine all weighted payments under the common divisor. -/
lemma fullPaid :
    Paid (blade T S Zed v G P + (2*√(score T S Zed v) +
        (localA T Zed v J M R).total + (localB S Zed v L N H).total))
      (mass T S Zed v J L M N R H G P) divisor := by
  have a := valid_normal T J Zed.row2 Zed.col1 M R v
  have b := valid_inverse S L Zed.col2 Zed.row1 N H v
  have c : 0 ≤ score T S Zed v := event_nn _ _ _ _
  exact (squarePaid T S Zed v G P).plus
    (((Paid.single (by norm_num : (0:ℝ) < 33*32) c (le_refl 2)).plus
      (Charges.paid a (a:=54*32) (b:=54*28) (c:=54*11) (d:=43*11)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))).plus
      (Charges.paid b (a:=66*33) (b:=66*22) (c:=66*10) (d:=49*10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)))

include d e in
/-- Obtain the old gap divided by 4900 from the normalized weighted loss. -/
theorem raw (h : Prior T.ask S.ask T.report S.report δ) :
    δ/4900*N₂ v ≤ mass T S Zed v J L M N R H G P / 65536 := by
  have a := (fullPaid T S Zed v J L M N R H G P).close
    (complete_price T S Zed v J L M N R H G P d e h)
    (le_trans arithmetic.le (by norm_num : (4773:ℝ)/65536 ≤ 4900/65536))
  linarith only [a]

end MIPStar.GapFormal.ScalePrice.Panel
