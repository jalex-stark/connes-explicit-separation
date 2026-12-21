import Connes.GapFormal.RollBound

/-! costtranscript.tex eq:ends. Three comparisons on the original vector. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin

section
open HS Wire Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Fintype A] [Fintype B] [Fintype G] [Fintype L] [Fintype T] [DecidableEq T]
  (u : ι × κ → ℂ) (P : Projectors G ι) (Q : Projectors L κ)
  (M : Projectors A ι) (N : Projectors B κ)
  (s : G → Bool) (t : L → Bool) (f : G → T) (g : L → T) (a : A → T) (b : B → T)

section

/-- Error probability of a comparison restricted to successful outcomes. -/
def err := event u P Q (Stack.disagree s t f g)

omit [Fintype T] in
/-- Restricted comparison error is nonnegative. -/
lemma err_nn : 0 ≤ err u P Q s t f g := event_nn ..

omit [Fintype T] in
/-- Reversing the players preserves the restricted comparison error. -/
lemma rev :
    err (reverse u) Q P t s g f = err u P Q s t f g := by
  rw [err,err,← reversed_event P Q u]
  congr 1
  funext i j
  simp only [Stack.disagree,show g i ≠ f j ↔ f j ≠ g i from ne_comm,Bool.and_comm (t i)]

open Stack
local notation "allOk" => (fun _ => true)

/-- Bound the root endpoint error by the costs of three intermediate comparisons. -/
theorem three :
    √(err u P Q s t f g) ≤ √(err u P N s allOk f b)+
      √(err u M N allOk allOk a b)+√(err u M Q allOk t a g) := by
  have h := two_success (predict P s f).onLeft (predict Q t g).onRight u u
    (predict N allOk b).onRight (predict M allOk a).onLeft (tensor_across _ _)
    (by rw [right_S,predict_true,one_kronecker_one])
    (by rw [left_S,predict_true,one_kronecker_one])
    (tensor_across _ _) (tensor_across _ _)
  have v : (1/2:ℝ) • (u+u) = u := by module
  rw [v,dist_symm _ _ u u (tensor_across _ _).symm,(tensor_across _ _).same,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  simp only [err,← mismatch_event,mismatch]
  exact h

end

/-! costfirst.tex. Averaging three costs and reducing a common comparison (sec:intermediate). -/

omit [Fintype T] in
/-- Applying the same map to both readings cannot increase disagreement. -/
theorem post {J : Type} [DecidableEq J] (l : T → J) :
    err u P Q s t (fun i => l (f i)) (fun j => l (g j)) ≤ err u P Q s t f g := by
  unfold err
  rw [← mass_left,← mass_left]
  refine HS.mass_le _ _ _ ?_
  intro i j
  simp only [Stack.disagree,Bool.and_eq_true,decide_eq_true_eq]
  exact fun h => ⟨h.1,fun e => h.2 (congrArg l e)⟩

omit [Fintype T] in
/-- Without failure outcomes the restricted event is ordinary disagreement. -/
lemma plain :
    err u P Q (fun _ => true) (fun _ => true) f g =
      event u P Q (fun i j => decide (f i ≠ g j)) := rfl

variable [Fintype U] (μ : Draw U) {x y z w : U → ℝ}
/-- Average the three-term root comparison using the triangle inequality. -/
theorem lift3 (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, √(w i) ≤ √(x i)+√(y i)+√(z i)) :
    √(μ.E w) ≤ √(μ.E x)+√(μ.E y)+√(μ.E z) := by
  have k := μ.lift_add (u:=fun i => (√(x i)+√(y i))^2) (v:=z) (f:=w)
    (fun i => by rw [sqrt_sq (by positivity)]; exact h i) (fun _ => sq_nonneg _) hz
  exact k.trans (add_le_add_left (μ.triangle hx hy fun _ => le_rfl) _)

end

/-! Translate the rectangular transcript proof to bipartite events (sec:intermediate). -/
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

section
open Stage

variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)

section
variable [Fintype G] (u : ι × κ → ℂ)
  (P : Projectors G ι) (C : Prefix F ι) (D : Full F κ) (s : Rules F G)

/-- Disagreement of the opened transcript triple with the prefix report. -/
def opened (E : Fin 4 ↪ F) :=
  (Steps).E fun j => (Pk).E fun p =>
    err u (C j (past j p.1)) (D p) ok ok (supply E (p.1 j) p.2) (triple j)

/-- Disagreement of a decoded node value with the reported claim. -/
def claim (i : Node) := (Pk).E fun p =>
  err u P (D p) s.ok ok (s.y p.1 i) (fun a => a.1 i)

/-- The opening error is nonnegative. -/
lemma opened_nn (E : Fin 4 ↪ F) : 0 ≤ opened u C D E :=
  Draw.nn _ fun _ => Draw.nn _ fun _ => err_nn ..

/-- Every node comparison error is nonnegative. -/
lemma claim_nn (i) : 0 ≤ claim u P D s i := Draw.nn _ fun _ => err_nn ..

/-- Identify the transcript matrix cost with the node comparison event. -/
lemma claim_eq (i) :
    mean D (flipped P) (rect u)ᵀ (s.broken i) = claim u P D s i := by
  apply Draw.cong
  intro p
  unfold Rules.broken
  rw [bill_mass,HS.mass_right]
  unfold err
  congr 1
  funext g a
  simp [Rules.bad,Stack.disagree]

omit [Fintype G] in
/-- Identify average stage cost with the physical opening error. -/
lemma opened_eq :
    s.openError D (fun j x => flipped (C j x)) (rect u)ᵀ = opened u C D s.alphabet := by
  apply Draw.cong
  intro j
  apply Draw.cong
  intro p
  rw [Rules.price,wrong_bill,bill_mass,HS.mass_right]
  unfold err
  congr 1
  funext i a
  simp only [Stack.disagree,Bool.true_and]
  exact decide_eq_decide.mpr ne_comm

/-- Bound initial claim error by the terminal and opening comparisons. -/
theorem inspect (q : Fintype.card F = 2^18) :
    claim u P D s 0 ≤ 5/3*(claim u P D s (Fin.last 153)+192*opened u C D s.alphabet) := by
  have h := s.correction D (fun j x => flipped (C j x)) (flipped P) (rect u)ᵀ q
  rwa [Rules.firstError,Rules.finalError,claim_eq,claim_eq,opened_eq] at h

end

/-! The line bridge at a single unpadded point (sec:intermediate). -/
open Wide (V Answer Lines through readAt Outcome)

section

/-- Physical line answer measurements indexed by raw affine lines. -/
abbrev Line (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] :=
  Lines F → Projectors (Answer F) ι
/-- A direction and evaluation parameter for a line through the tested point. -/
abbrev Bearing (F : Type) := V F × F
/-- Read the terminal claim from a transcript. -/
def last (a : Chain F) := a.1 (Fin.last 153)

variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι)
  (M : Line F ι) (N : Line F κ) (D : Full F κ) (h : V F → F → F)

/-- Compare a successful label to the opposite line evaluation. -/
def see (x : V F) (e : Bearing F) :=
  err u P (N (through x e)) Option.isSome ok (fun l => read l x) (readAt e.2)
/-- Compare two line evaluations at the shared point. -/
def hit (x : V F) (d e : Bearing F) :=
  err u (M (through x d)) (N (through x e)) ok ok (readAt d.2) (readAt e.2)
/-- Compare the payload computed from a line answer to the last claim. -/
def meet (p : Packet F) (d : Bearing F) :=
  err u (M (through p.1 d)) (D p) ok ok (fun a => h p.1 (readAt d.2 a)) last
/-- Compare the decoded payload directly to the last claim. -/
def atEnd (p : Packet F) :=
  err u P (D p) Option.isSome ok (fun l => h p.1 (read l p.1)) last

/-- Connect the endpoint measurements via two line comparisons at one point. -/
theorem single (p : Packet F) (d e : Bearing F) :
    √(atEnd u P D h p) ≤ √(see u P N p.1 e)+√(hit u M N p.1 d e)+√(meet u M D h p d) := by
  have a := three u P (D p) (M (through p.1 d)) (N (through p.1 e)) Option.isSome ok
    (fun l => h p.1 (read l p.1)) last (fun b => h p.1 (readAt d.2 b))
    (fun b => h p.1 (readAt e.2 b))
  refine a.trans (add_le_add_left (add_le_add (sqrt_le_sqrt ?_) (sqrt_le_sqrt ?_)) _)
  · exact post u P _ _ _ (fun l => read l p.1) (readAt e.2) (h p.1)
  · exact post u _ _ _ _ (readAt d.2) (readAt e.2) (h p.1)

end

/-! The two lines are independent conditional on the full point (sec:intermediate). -/
variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι)
  (M : Line F ι) (N : Line F κ) (D : Full F κ) (h : V F → F → F)

/-- Mean disagreement of a successful prediction with the opposite line. -/
def predict := (Pts).E fun x => (Dirs).E (see u P N x)
/-- Mean disagreement between a line payload and the transcript endpoint. -/
def align := (Pk).E fun p => (Dirs).E (meet u M D h p)

/-- Prediction disagreement is nonnegative. -/
lemma predict_nn : 0 ≤ predict u P N := Draw.nn _ fun _ => Draw.nn _ fun _ => err_nn ..
/-- Payload alignment error is nonnegative. -/
lemma align_nn : 0 ≤ align u M D h := Draw.nn _ fun _ => Draw.nn _ fun _ => err_nn ..
/-- Raw point disagreement is nonnegative. -/
lemma clash_nn : 0 ≤ Wide.clash u M N :=
  Draw.nn _ fun _ => Draw.nn _ fun _ => Draw.nn _ fun _ => event_nn ..

/-- Average the endpoint comparison over two conditionally independent lines. -/
theorem finish :
    √((Pk).E (atEnd u P D h)) ≤ √(predict u P N)+√(Wide.clash u M N)+√(align u M D h) := by
  have a := lift3 ((Pk).product ((Dirs).product (Dirs)))
    (x:=fun t => see u P N t.1.1 t.2.2)
    (y:=fun t => hit u M N t.1.1 t.2.1 t.2.2)
    (z:=fun t => meet u M D h t.1 t.2.1) (w:=fun t => atEnd u P D h t.1)
    (fun _ => err_nn ..) (fun _ => err_nn ..) (fun _ => err_nn ..)
    (fun t => single u P M N D h t.1 t.2.1 t.2.2)
  simp only [Draw.product_E,Draw.const] at a
  simp only [Wire.uniform_prod (X:=V F) (Y:=Report F)] at a
  simpa only [Draw.const,Wire.uniform_prod (X:=V F) (Y:=Report F),predict,Wide.clash,
    align,hit,plain] using a

/-- Raw line disagreement is invariant under exchanging the players. -/
theorem clash_rev :
    Wide.clash (reverse u) N M = Wide.clash u M N := by
  unfold Wide.clash
  apply Draw.cong
  intro x
  rw [Draw.flip]
  refine Draw.cong _ fun d => Draw.cong _ fun e => ?_
  exact rev u (M (through x d)) (N (through x e)) ok ok (readAt d.2) (readAt e.2)

end

/-! Scalar charges for the two paths before averaging orientations (sec:intermediate). -/

/-- Charge a one-sided initial discrepancy to the four observed costs. -/
lemma one_tariff {i u c z p a : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (h : √u ≤ √z+√p+√a) (k : i ≤ 5/3*(u+192*c)) :
    41/20*i ≤ 7*z+11*p+21*a+656*c := by
  have e := (sqrt_le_iff.mp h).2
  have f : (√z+√p+√a)^2 ≤ 2*z+3*p+6*a := by
    linarith only [sq_sqrt hz,sq_sqrt hp,sq_sqrt ha,sq_nonneg (2*√z-3*√p),
      sq_nonneg (2*√z-6*√a),sq_nonneg (3*√p-6*√a)]
  linarith only [e,f,k,hz,hp,ha]

/-- Combine the two initial discrepancies and their direct comparison. -/
lemma pair_tariff {r i j b : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hb : 0 ≤ b)
    (h : √r ≤ √i+√b+√j) :
    r ≤ 99/100*(41/20*i+41/20*j+100*b) := by
  have e := (sqrt_le_iff.mp h).2
  linarith only [e,sq_sqrt hi,sq_sqrt hj,sq_sqrt hb,hi,hj,hb,
    sq_nonneg (√i-√j),sq_nonneg (√i+√j-80*√b)]

/-- Pay simultaneously for decoder failure and the first line comparisons. -/
lemma pilot_tariff {z x p : ℝ} (hp : 0 ≤ p)
    (hx : x ≤ 2*21^2*p)
    (hz : (1-4/1000)*√z ≤ √(2*p)+4/1000*√x) :
    x+7*z+11*p ≤ 911*p := by
  have a := sqrt_le_sqrt hx
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2*21^2)] at a
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hz
  have i := mul_le_mul_of_nonneg_right (show √(2:ℝ) ≤ 142/100 from
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (sqrt_nonneg p)
  have j := mul_le_mul_of_nonneg_right (show √((2:ℝ)*21^2) ≤ 30 from
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (sqrt_nonneg p)
  have k : √z ≤ 31/20*√p := by linarith only [hz,a,i,j,sqrt_nonneg p]
  have l := (sqrt_le_iff.mp k).2
  rw [mul_pow,sq_sqrt hp] at l
  linarith only [hx,l,hp]

/-! The one-sided first claim for the actual payload and address (sec:intermediate). -/
section
open Stage

variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)
open Wide (V Answer Lines through readAt Outcome)

section
variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι)
  (M : Line F ι) (N : Line F κ) (D : Full F κ) (h : V F → F → F)

/-- Read the initial claim from a transcript. -/
def init (a : Chain F) := a.1 0
/-- Compare a successful label's target value with the initial claim. -/
def start (t : Outcome F → F) := (Pk).E fun z => err u P (D z) Option.isSome ok t init

/-- The initial comparison error is nonnegative. -/
lemma start_nn (t : Outcome F → F) : 0 ≤ start u P D t :=
  Draw.nn _ fun _ => err_nn ..

variable (C : Prefix F ι)
/-- Weighted price of prediction, point, alignment and opening errors. -/
def ledger (E : Fin 4 ↪ F) :=
  7*predict u P N+11*Wide.clash u M N+21*align u M D h+656*opened u C D E
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

/-- Actual grid sum associated with one decoded label and address pair. -/
def target (d : Bool) (l : Outcome F) := First.total r e c d p l w

/-- Charge the initial claim comparison on one side to the physical test prices. -/
theorem on_side (q : Fintype.card F = 2^18) (d : Bool) :
    41/20*start u P D (target r e c p w d) ≤
    ledger u P M N D (payload r e c d p w) C r.sym := by
  have k := inspect u P C D (rules r e c d p w q) q
  have i (z : V F) : (rules r e c d p w q).y z 0 = target r e c p w d := by
    funext l
    simp only [rules,truth,target,Stage.initial,First.total]
    exact sum_congr rfl fun x _ => congrArg (polyH r e c d p w l)
      (show Stage.grid r.sym x = First.grid r x by funext i; rfl)
  have a (z : V F) : (rules r e c d p w q).y z (Fin.last 153) =
      fun l => payload r e c d p w z (read l z) := by
    funext l
    simp only [rules,truth,Stage.terminal,polyH]
  simp only [claim,i,a] at k
  exact one_tariff (predict_nn u P N) (clash_nn u M N)
    (align_nn u M D (payload r e c d p w)) (finish u P M N D (payload r e c d p w)) k

end

/-! The initial comparison on both full prompts. -/
variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι) (Q : Projectors (Outcome F) κ)
  (U : Full F ι) (D : Full F κ) (a b : Outcome F → F)

/-- Compare the initial claims on both full transcripts. -/
def cross := (Pk).E fun z => err u (U z) (D z) ok ok init init
/-- The initial cross comparison error is nonnegative. -/
lemma cross_nn : 0 ≤ cross u U D := Draw.nn _ fun _ => err_nn ..

/-- Use the two initial comparisons to control disagreement of the target values. -/
theorem both :
    err u P Q Option.isSome Option.isSome a b ≤
      99/100*(41/20*start u P D a+41/20*start (reverse u) Q U b+100*cross u U D) := by
  apply pair_tariff (start_nn ..) (start_nn ..) (cross_nn ..)
  have k := lift3 (Pk)
    (w:=fun _ => err u P Q Option.isSome Option.isSome a b)
    (x:=fun z => err u P (D z) Option.isSome ok a init)
    (y:=fun z => err u (U z) (D z) ok ok init init)
    (z:=fun z => err (reverse u) Q (U z) Option.isSome ok b init)
    (fun _ => err_nn ..) (fun _ => err_nn ..) (fun _ => err_nn ..)
    (fun z => by dsimp only; rw [rev]; exact three u P Q (U z) (D z) _ _ _ _ _ _)
  rw [Draw.const] at k
  exact k

end

/-! Separate failure from detection on two successes. -/
section

/-- Minimum detection probability used for two successful labels. -/
def fraction : ℝ := 99/100

variable {Z : Type} [Fintype A] [Fintype B] (P : Projectors A ι) (Q : Projectors B κ)
  (s : A → Bool) (t : B → Bool) (u : ι × κ → ℂ)

variable [Fintype Z] [DecidableEq F] (p : Draw Z)
  (f : Z → A → F) (g : Z → B → F)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Use the raw collision bound or charge one of the two failed local conditions. -/
private lemma unitDetect {x : ℝ} (hx : 0 ≤ x) (i j k : Bool) (v w : Z → F)
    (h : i → j → k → p.E (fun z => if v z = w z then 1 else 0) ≤ 460/262144) :
    fraction*(if i then x else 0) ≤
      fraction*(if !j then x else 0)+fraction*(if !k then x else 0)+
      p.E (fun z => if j && k && decide (v z ≠ w z) then x else 0) := by
  by_cases hj : j
  · by_cases hk : k
    · simp only [hj,hk,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,
        mul_zero,zero_add,decide_eq_true_eq]
      by_cases hi : i
      · have e := mul_le_mul_of_nonneg_right (h hi hj hk) hx
        have h' : p.E (fun z => if v z ≠ w z then x else 0) =
            x-p.E (fun z => if v z = w z then 1 else 0)*x := by
          rw [← p.scale']
          conv_rhs => lhs; rw [← p.const x]
          rw [← p.sub]
          refine p.cong fun z => ?_
          by_cases hv : v z = w z <;> simp [hv]
        rw [if_pos hi,h',fraction]
        linarith only [e,hx]
      · rw [if_neg hi,mul_zero]
        exact p.nn fun z => by split <;> first | exact hx | exact le_rfl
    · cases i <;> simp [hj,hk,p.const,fraction]
      linarith only [hx]
  · cases i <;> cases k <;> simp [hj,p.const,fraction] <;> linarith only [hx]

variable [Fintype F]

/-- Detection after averaging the fresh weight. Both decoder measurements and the common vector
are fixed before the index. -/
theorem detect (b : A → B → Bool)
    (h : ∀ i j, b i j → s i → t j →
      p.E (fun z => if f z i = g z j then 1 else 0) ≤ 460/262144) :
    fraction*event u P Q b ≤ fraction*N₂ (failL P s *ᵥ u)+
      fraction*N₂ (failR Q t *ᵥ u)+
      p.E (fun z => N₂ (Stack.mismatch P Q s t (f z) (g z) *ᵥ u)) := by
  rw [left_event P Q,right_event P Q]
  simp only [Stack.mismatch_event,event,p.sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => unitDetect p
    (pair_nn u (P.pos _) (Q.pos _)) _ _ _ (fun z => f z i) (fun z => g z j) (h i j)

end

/-! costtranscript.tex. Apply the successful-label detection estimate to the powered seed (sec:sums). -/
open Stage

variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)
open Wide (V Answer Lines through readAt Outcome)

variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι) (Q : Projectors (Outcome F) κ)
  (U : Full F ι) (D : Full F κ) (a b : Outcome F → F)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

/-- Rejection of the original powered game on the two extracted records. -/
def old (i j : Outcome F) :=
  reject (original e) p.1 p.2 (recover r e i) (recover r e j)

/-- Failure mass of the first decoder measurement. -/
def miss (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι) :=
  N₂ (failL P Option.isSome *ᵥ u)

include P in
omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- The right decoder failure equals left failure on the reversed vector. -/
lemma miss_reverse :
    N₂ (failR Q Option.isSome *ᵥ u) = miss (reverse u) Q := by
  rw [miss,right_event P Q,left_event Q P]
  exact (reversed_event P Q u (fun _ j => !(Option.isSome j))).symm

/-- Bound rejection by both decoder failures and the mean successful comparison. -/
theorem at_pair (q : Fintype.card F = 2^18) (v : First.Weight F → ℝ)
    (h : ∀ w, err u P Q Option.isSome Option.isSome
      (target r e c p w false) (target r e c p w true) ≤ 99/100*v w) :
    event u P Q (old r e p) ≤ miss u P+miss (reverse u) Q+(Wts).E v := by
  have k := detect P Q Option.isSome Option.isSome u (Wts)
    (fun w => target r e c p w false) (fun w => target r e c p w true)
    (old r e p) (fun i j a _ _ =>
      First.separate r e c p q (a:=i) (b:=j) (by simpa [old,reject] using a))
  rw [miss_reverse u P Q] at k
  simp only [Stack.mismatch_event,fraction] at k
  have l := (Wts).mono h
  rw [Draw.scale] at l
  unfold err at l
  unfold miss
  unfold miss at k
  linarith only [k,l]

end MIPStar.GapFormal.ScalePrice.First.Arc
