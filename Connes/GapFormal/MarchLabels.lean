import Connes.GapFormal.MarchBound

/-! costshift.tex. Successive readouts and diagonal multipliers (sec:freegame). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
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

section
variable {A B ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : Projectors A ι) (v : ι → ℂ)
variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- Pull a diagonal multiplier back through grouping. -/
lemma diag_group (f : A → S) (e : S → ℝ) :
    diag (group M f) e = diag M (fun a => e (f a)) := by
  simp only [diag,group,BridgeHybrid.part,Finset.smul_sum,smul_ite,smul_zero]
  rw [sum_comm]
  simp

/-- Projective measurements coincide when all their effects coincide. -/
lemma same_measure {P R : Projectors A ι} (h : ∀ a, P.E a = R.E a) : P = R := by
  cases P
  cases R
  congr 1
  exact funext h

/-- Successive grouping is grouping by the composite map. -/
lemma regroup (f : A → S) (g : S → T) :
    group (group M f) g = group M (fun a => g (f a)) := by
  refine same_measure fun t => ?_
  change coarse (group M f) g t = coarse M (fun a => g (f a)) t
  rw [part_diag,diag_group,part_diag]

omit [Fintype S] in
/-- A grouped projection keeps each constituent effect and annihilates the others. -/
lemma mul_part (f : A → S) (s : S) (a : A) :
    M.E a * coarse M f s = if f a = s then M.E a else 0 := by
  rw [part_diag,apply_diag]
  by_cases h : f a = s <;> simp [h]

/-- Evaluate a grouped diagonal multiplier on one original outcome. -/
lemma mul_band (f : A → S) (g : S → ℝ) (a : A) :
    M.E a * diag (group M f) g = g (f a) • M.E a := by rw [diag_group,apply_diag]

/-- Pull a sign observable back through grouping. -/
lemma obs_group (f : A → S) (e : S → Bool) :
    obs (group M f) e = obs M (fun a => e (f a)) :=
  diag_group M f (fun x => sgn (e x))

end

/-! Conjugating local answers by a sign observable (sec:freegame). -/
section
variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {M : Projectors A ι} {N : Projectors B ι} (v : ι → ℂ)
variable {V : Type} [Fintype V] (X : Projectors V ι) (f : V → Bool)

/-- Conjugation by an involution preserves idempotence. -/
lemma conjugation (T A : Op ι) (h : T*T = 1) (a : A*A = A) :
    T*A*T * (T*A*T) = T*A*T := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T T,h,Matrix.one_mul,← Matrix.mul_assoc A A,a]

/-- Read an answer in the translated basis. -/
def reflect (M : Projectors A ι) : Projectors A ι where
  E a := obs X f * M.E a * obs X f
  pos a := by
    simpa only [obs_star] using
      ((M.pos a).posSemidef.mul_mul_conjTranspose_same (obs X f)).nonneg
  sum := by rw [← Matrix.sum_mul,← Matrix.mul_sum,M.sum,Matrix.mul_one,obs_square]
  proj a := conjugation _ _ (obs_square X f) (M.proj a)

/-- Conjugating the first measurement preserves commutation with the opposite one. -/
lemma Apart.reflectL {X : Projectors V ι} (h : Apart M N) (g : Apart X N) :
    Apart (reflect X f M) N := by
  intro a b
  have e : Commute (obs X f) (N.E b) := g.mult (fun u => sgn (f u)) b
  exact (e.mul_left (h a b)).mul_left e

/-- Transfer a conjugating sign to the input when computing a squared norm. -/
lemma turn_sq (M : Projectors A ι) (a : A) :
    N₂ ((reflect X f M).E a *ᵥ v) = N₂ (M.E a *ᵥ obs X f *ᵥ v) := by
  simp only [reflect,← mulVec_mulVec,sq_unit (obs_unit X f)]

/-- Conjugation by a sign commutes with grouping outcomes. -/
lemma reflect_group {S : Type} [Fintype S] [DecidableEq S]
    (M : Projectors A ι) (g : A → S) :
    group (reflect X f M) g = reflect X f (group M g) := by
  refine same_measure fun s => ?_
  simp only [group,BridgeHybrid.part,reflect,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun a _ => by split <;> simp

end

/-! Opposite data and joint readouts (sec:freegame). -/
section

/-- The joint and opposite data fields for a single old player. -/
structure Tags (Q V I A B : Type) [AddCommGroup V] where
  scheme : Scheme Q V
  ask : V → Q
  label : A → Q × V
  old : A → I
  seed : B → V
  answer : B → I

variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (D : Projectors B ι) (v : ι → ℂ)
local notation "Z" => Q × V

/-- Extract the question component of a joint answer. -/
def item (a : A) := (T.label a).1
/-- Compute the question associated to the opposite seed. -/
def index (b : B) := T.ask (T.seed b)
/-- Compare the joint label to the question and answer given by the data. -/
def compare (a : A) (b : B) := mismatch (item T a,T.old a) (index T b,T.answer b)
/-- Cost of disagreement with the opposite data. -/
def copy := risk J D v (compare T)

omit [Fintype V] [Fintype I] [DecidableEq V] in
/-- Cost of transferring the question from opposite data. -/
lemma copy_le {J : Projectors A ι} {D : Projectors B ι} (h : Apart J D) :
    risk (group J (item T)) (group D (index T)) v mismatch ≤ copy T J D v := by
  rw [readout v h]
  refine risk_mono v J D ?_
  intro a b
  simp only [compare,mismatch,decide_eq_true_eq]
  exact fun hn he => hn (congrArg Prod.fst he)

/-- Signed difference after selecting the question using the opposite measurement. -/
def moved (q : Q) (k : V) :=
  walk T.scheme X q k *ᵥ coarse D (index T) q *ᵥ v -
    signed T.scheme (group J T.label) q k *ᵥ v

omit [Fintype I] in
/-- Control the displacement caused by changing the question projector. -/
lemma moved_sq {J : Projectors A ι} {D : Projectors B ι} (h : Apart J D) (k : V) :
    (∑ q, N₂ (moved T J X D v q k -
      cost T.scheme (group J T.label) X v q k)) ≤ 2*copy T J D v := by
  have b (q : Q) : branch (group J T.label) q = coarse J (item T) q :=
    congrArg (fun P : Projectors Q ι => P.E q) (regroup J T.label Prod.fst)
  simp only [moved,cost,b,sub_sub_sub_cancel_right,← mulVec_sub,walk,sq_unit (obs_unit _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (copy_le T v h) (by norm_num : (0:ℝ) ≤ 2))
  rw [mis_symm v (h.coarsen _ _),← opposite v (h.coarsen _ _).symm]
  exact le_rfl

end

/-! Diagonal restriction to the question on each data outcome (sec:freegame). -/
variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (D : Projectors B ι) (v : ι → ℂ)
local notation "Z" => Q × V

section

/-- Signed difference at the question chosen by one data outcome. -/
def target (b : B) (k : V) :=
  walk T.scheme X (index T b) k *ᵥ D.E b *ᵥ v -
    signed T.scheme (group J T.label) (index T b) k *ᵥ D.E b *ᵥ v

/-- A pointwise upper bound passes to the expectation. -/
lemma cap {U₀ : Type} [Fintype U₀] (p : Draw U₀) {f : U₀ → ℝ} {b : ℝ} (h : ∀ x, f x ≤ b) :
    p.E f ≤ b := (p.mono h).trans_eq (p.const b)

section
variable {J X D}

omit [Fintype I] [DecidableEq I] in
/-- Identify the target as a projection of the moved array. -/
lemma target_eq (h : Apart J D) (g : Apart X D) (b : B) (k : V) :
    target T J X D v b k = D.E b *ᵥ moved T J X D v (index T b) k := by
  have hw (q : Q) : Commute (walk T.scheme X q k) (D.E b) :=
    g.mult (fun u => sign T.scheme q u k) b
  have hs (q : Q) : Commute (signed T.scheme (group J T.label) q k) (D.E b) :=
    (h.coarseL T.label).mult _ b
  rw [moved,target,mulVec_sub,commute_vec _ (hw _).symm,commute_vec _ (hs _).symm,
    mulVec_mulVec _ (D.E b) (coarse D (index T) (index T b)),mul_part,if_pos rfl]

omit [Fintype I] [DecidableEq I] in
/-- Restrict the sum over questions to the one selected by each data outcome. -/
lemma restrict (h : Apart J D) (g : Apart X D) (k : V) :
    ∑ b, N₂ (target T J X D v b k) ≤ ∑ q, N₂ (moved T J X D v q k) := by
  simp only [target_eq T v h g]
  calc
    _ ≤ ∑ b, ∑ q, N₂ (D.E b *ᵥ moved T J X D v q k) :=
      sum_le_sum fun b _ => single_le_sum (f:=fun q => N₂ (D.E b *ᵥ moved T J X D v q k))
        (fun _ _ => sq_nonnegative _) (mem_univ _)
    _ = _ := by rw [sum_comm]; simp only [total]

omit [Fintype I] in
/-- Control the selected array by its movement and the original signed energy. -/
lemma selected_data (h : Apart J D) (g : Apart X D) :
    √((U V).E (fun k => ∑ b, N₂ (target T J X D v b k))) ≤
    √2*√(copy T J D v) + √(energy T.scheme (group J T.label) X v) := by
  refine (sqrt_le_sqrt ((U V).mono (restrict T v h g))).trans ?_
  refine (average (U V) (fun k q => moved T J X D v q k)
    (fun k q => cost T.scheme (group J T.label) X v q k)).trans ?_
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact add_le_add (sqrt_le_sqrt (cap _ (moved_sq T X v h))) le_rfl

end

end

/-! Signed summands on the opposite answer stack (sec:freegame). -/
section

/-- Apply the sign for the selected question to a data branch. -/
def signedData (b : B) (k : V) :=
  signed T.scheme (group J T.label) (index T b) k *ᵥ D.E b *ᵥ v

/-- Part of the data comparison cost associated with one opposite outcome. -/
def partialCost (b : B) :=
  ∑ a, if compare T a b then N₂ (J.E a *ᵥ D.E b *ᵥ v) else 0

omit [Fintype Q] [Fintype V] [Fintype I] [DecidableEq V] in
/-- Each partial cost is nonnegative. -/
lemma partial_nn (b : B) : 0 ≤ partialCost T J D v b :=
  sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl

omit [Fintype I] [DecidableEq I] in
/-- A signed joint block has at most its unsigned mass. -/
lemma signed_contract (b : B) (k : V) (a : A) :
    N₂ (J.E a *ᵥ signedData T J D v b k) ≤ N₂ (J.E a *ᵥ D.E b *ᵥ v) := by
  rw [signedData,signed,mulVec_mulVec,mul_band,smul_mulVec,sq_scale]
  unfold coeff
  split
  · rw [sign_sq,one_mul]
  · rw [zero_pow (by decide),zero_mul]
    exact sq_nonnegative _

/-- Cost of failing the data comparison after the signed move. -/
def penalty (b : B) (k : V) :=
  ∑ a, if mismatch (T.old a) (T.answer b) then
    N₂ (J.E a *ᵥ walk T.scheme X (index T b) k *ᵥ D.E b *ᵥ v) else 0

omit [Fintype I] in
/-- Bound the conditional penalty by the movement and original partial error. -/
lemma penalty_le (b : B) (k : V) :
    penalty T J X D v b k ≤
      (√(N₂ (target T J X D v b k)) + √(partialCost T J D v b))^2 := by
  refine (mask J (walk T.scheme X (index T b) k *ᵥ D.E b *ᵥ v)
    (signedData T J D v b k) (fun a => mismatch (T.old a) (T.answer b))).trans ?_
  refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (sqrt_le_sqrt ?_)) _
  refine sum_le_sum fun a _ => ?_
  by_cases e : mismatch (T.old a) (T.answer b)
  · have m : compare T a b := by
      simp only [compare,mismatch,decide_eq_true_eq] at e ⊢
      exact fun h => e (congrArg Prod.snd h)
    rw [if_pos e,if_pos m]
    exact signed_contract T J D v b k a
  rw [if_neg e]
  split
  · exact sq_nonnegative _
  exact le_rfl

end

/-! Summing the root penalty over seeds and private tapes (sec:freegame). -/
section
variable (M : Projectors (Q × V) ι) (R : Fin 3 → Projectors (Q × V) ι)

/-- Root cost of the data, mirror and reference comparisons. -/
def bill := (1+√2)*√(copy T J D v) + price T.scheme (group J T.label) X M R v

omit [Fintype I] in
/-- Sum the conditional penalties over the data measurement. -/
lemma penalty_sum (k : V) :
    ∑ b, penalty T J X D v b k ≤
    (√(∑ b, N₂ (target T J X D v b k)) + √(copy T J D v))^2 :=
  (sqrt_le_iff.mp (Signal.sum_triangle (fun b => sq_nonnegative (target T J X D v b k))
    (partial_nn T J D v) (fun b => penalty_le T J X D v b k))).2

variable {J X D M R}

omit [Fintype I] in
/-- Bound the mean root penalty of the recovered measurement. -/
theorem recover (h : Apart J D) (g : Apart X D) (hm : Apart J M) (gm : Apart X M)
    (hr : ∀ i, Apart J (R i)) (gr : ∀ i, Apart X (R i)) :
    √((U V).E (fun k => ∑ b, penalty T J X D v b k)) ≤ bill T J X D v M R := by
  have e := (U V).triangle
    (fun k => sum_nonneg (s:=univ) fun b _ => sq_nonnegative (target T J X D v b k))
    (fun _ => risk_nn v J D (compare T)) (penalty_sum T J X D v)
  rw [Draw.const] at e
  have a := selected_data T v h g
  have b := joint T.scheme v R (hm.coarseL T.label) gm
    (fun i => (hr i).coarseL T.label) gr
  refine (e.trans (add_le_add (a.trans (add_le_add le_rfl b)) le_rfl)).trans ?_
  unfold bill copy
  exact le_of_eq (by ring)

end

/-! costshift.tex and costpacked.tex, sec:packed. Comparing the old answers on a data branch. -/
variable {C : Type} [Fintype C] [DecidableEq C] (report : V → I → C)

section

/-- Measurement of an old answer, translated in the question fiber. -/
def restore (q : Q) (k : V) :=
  group (reflect X (fun u => T.scheme.mark q u k) J) T.old

/-- Recover a summary by conjugating the old answer measurement at a seed. -/
def recovered (s k : V) := group (restore T J X (T.ask s) k) (report s)
/-- Read a summary from the opposite data measurement. -/
def known (s : V) := group D (fun b => report s (T.answer b))
/-- Project the input onto the specified seed outcome. -/
def dataVector (s : V) := coarse D T.seed s *ᵥ v
/-- Record the seed together with its reported summary. -/
def ticket (b : B) := (T.seed b,report (T.seed b) (T.answer b))

omit [Fintype Q] [DecidableEq Q] [DecidableEq V] in
/-- The recovered and known summary measurements commute. -/
lemma restore_apart {J : Projectors A ι} {X : Projectors V ι} {D : Projectors B ι}
    (h : Apart J D) (g : Apart X D) (s k : V) :
    Apart (recovered T J X report s k) (known T D report s) :=
  (((h.reflectL _ g).coarseL _).coarsen _ _)

omit [Fintype Q] [DecidableEq Q] in
/-- Charge a summary mismatch to disagreement of the underlying answers. -/
lemma restore_charge {J : Projectors A ι} {X : Projectors V ι} {D : Projectors B ι}
    (h : Apart J D) (g : Apart X D) (s k : V) :
    risk (recovered T J X report s k) (known T D report s)
      (dataVector T D v s) mismatch ≤
    risk (reflect X (fun u => T.scheme.mark (T.ask s) u k) J) D (dataVector T D v s)
      (fun a b => mismatch (T.old a) (T.answer b)) := by
  rw [recovered,restore,regroup,known,readout _ (h.reflectL _ g)]
  refine risk_mono _ _ _ ?_
  intro a b
  simp only [mismatch,decide_eq_true_eq]
  exact fun e r => e (congrArg (report s) r)

omit [Fintype Q] [Fintype I] [DecidableEq Q] in
/-- Sum the recovered comparisons over all seeds using the signed penalty. -/
lemma restore_total (k : V) :
    ∑ s, risk (reflect X (fun u => T.scheme.mark (T.ask s) u k) J) D
      (dataVector T D v s) (fun a b => mismatch (T.old a) (T.answer b)) =
    ∑ b, penalty T J X D v b k := by
  unfold risk
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (T.seed b)]
  · simp only [dataVector,mulVec_mulVec _ (D.E b),mul_part,turn_sq]
    rfl
  · intro s _ e
    simp only [dataVector,mulVec_mulVec _ (D.E b),mul_part,if_neg (Ne.symm e),
      zero_mulVec,mulVec_zero,zero,ite_self,sum_const_zero]
  simp

end

/-! Summary arrays and their norm (sec:freegame). -/

/-- Vector array of the recovered summary at each seed. -/
def actual (s k : V) (c : C) :=
  (recovered T J X report s k).E c *ᵥ dataVector T D v s

/-- Vector array of the known summary at each seed. -/
def certified (s : V) (c : C) :=
  (known T D report s).E c *ᵥ dataVector T D v s

omit [Fintype Q] [Fintype I] [Fintype A] [DecidableEq Q] [DecidableEq I] in
/-- The known array is measured by the joint seed and summary ticket. -/
lemma ticket_eq (s : V) (c : C) :
    certified T D v report s c = (group D (ticket T report)).E (s,c) *ᵥ v := by
  have e : (known T D report s).E c * coarse D T.seed s =
      (group D (ticket T report)).E (s,c) := by
    change coarse D (fun b => report s (T.answer b)) c * coarse D T.seed s =
      coarse D (ticket T report) (s,c)
    rw [part_diag,part_diag,part_diag,diag_mul]
    refine congrArg (diag D) (funext fun b => ?_)
    by_cases h : T.seed b = s
    · simp [ticket,h]
    · simp [ticket,h]
  rw [certified,dataVector,mulVec_mulVec,e]

variable {J X D} {M : Projectors (Q × V) ι} {R : Fin 3 → Projectors (Q × V) ι}

omit [Fintype Q] [DecidableEq Q] in
/-- Charge squared distance of the two arrays to the total signed penalty. -/
lemma measured (h : Apart J D) (g : Apart X D) (k : V) :
    ∑ s, ∑ c, N₂ (actual T J X D v report s k c - certified T D v report s c) ≤
      2 * ∑ b, penalty T J X D v b k := by
  rw [← restore_total,mul_sum]
  refine sum_le_sum fun s _ => ?_
  simp only [actual,certified,opposite (dataVector T D v s) (restore_apart T report h g s k)]
  exact mul_le_mul_of_nonneg_left (restore_charge T v report h g s k) (by norm_num)

/-- Average the summary comparison over the private tape. -/
theorem labels (h : Apart J D) (g : Apart X D) (hm : Apart J M) (gm : Apart X M)
    (hr : ∀ i, Apart J (R i)) (gr : ∀ i, Apart X (R i)) :
    √((U V).E fun k => ∑ s, ∑ c, N₂
      (actual T J X D v report s k c - certified T D v report s c)) ≤
      √2 * bill T J X D v M R := by
  refine (sqrt_le_sqrt ((U V).mono (measured T v report h g))).trans ?_
  rw [Draw.scale,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (recover T v h g hm gm hr gr) (sqrt_nonneg _)

end MIPStar.GapFormal.ScalePrice.Travel
