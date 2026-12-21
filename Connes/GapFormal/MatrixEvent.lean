import Connes.GapFormal.ReportGrouping

/-! Dinur/paper/costdirect.tex, the three-term comparison between
two successes and the change of vector in the endpoint comparison (sec:direct). -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice

section
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
open Real

namespace Stack

variable {A ι : Type} [Fintype A] [Fintype ι]
  (H K : Stack A ι) (u v : ι → ℂ)

/-- Squared triangle inequality for complex vectors. -/
lemma vector_add : N₂ (u+v) ≤ (√(N₂ u)+√(N₂ v))^2 := by
  have h := le_sqrt_of_sq_le (cauchy u v)
  rw [sqrt_mul (sq_nonnegative _)] at h
  rw [sq_plus,add_sq,sq_sqrt (sq_nonnegative _),sq_sqrt (sq_nonnegative _)]
  linarith only [h]

/-- Squared distance is independent of the order of subtraction. -/
lemma flip_sub : N₂ (u-v) = N₂ (v-u) := by rw [sq_sub,sq_sub,ip_sym u,add_comm (N₂ u)]

/-- Triangle inequality for the square root of the vector energy. -/
lemma triangle (w : ι → ℂ) :
    √(N₂ (u-w)) ≤ √(N₂ (u-v))+√(N₂ (v-w)) := by
  exact sqrt_le_iff.mpr ⟨by positivity,by simpa using vector_add (u-v) (v-w)⟩

/-- Normalize by the square root of two as in eq:dualtest. -/
def size (X : A → ι → ℂ) := √(∑ a, N₂ (X a))/√2

/-- Stack size is subadditive. -/
lemma size_add (X Y : A → ι → ℂ) :
    size (X+Y) ≤ size X+size Y := by
  rw [size,size,size,← add_div]
  exact div_le_div_of_nonneg_right
    (sum_triangle (fun _ => sq_nonnegative _) (fun _ => sq_nonnegative _)
      (fun a => vector_add _ _)) (sqrt_nonneg _)

/-- Applying one orthogonal cut to the entire stack contracts its size. -/
lemma size_cut {E : Op ι} (h : Orth E) (X : A → ι → ℂ) :
    size (fun a => E *ᵥ X a) ≤ size X :=
  div_le_div_of_nonneg_right (sqrt_le_sqrt (sum_le_sum fun a _ => h.contract (X a)))
    (sqrt_nonneg _)

/-- The stack of projected components costs at most the vector norm divided by the square root of
two. -/
lemma size_move : size (fun a => H.E a *ᵥ u) ≤ √(N₂ u)/√2 :=
  div_le_div_of_nonneg_right (sqrt_le_sqrt (H.contraction u)) (sqrt_nonneg _)

/-- Labelwise difference restricted to simultaneous success. -/
def delta (a : A) := (H.E a*K.S) *ᵥ u - (H.S*K.E a) *ᵥ v

/-- The normalized stack size is the root of half the summed distance. -/
lemma size_delta : size (H.delta K u v) = √(H.dist K u v/2) :=
  (sqrt_div (sum_nonneg fun _ _ => sq_nonnegative _ : 0 ≤ H.dist K u v) 2).symm

/-- The two-vector comparison distance is nonnegative. -/
lemma dist_nn : 0 ≤ H.dist K u v := sum_nonneg fun _ _ => sq_nonnegative _

/-- At a common vector the size equals the norm of the mismatch component. -/
lemma delta_self (h : H.Across K) :
    size (H.delta K u u) = √(N₂ (H.miss K *ᵥ u)) := by
  rw [size_delta,h.same,mul_div_cancel_left₀ _ (by norm_num)]

/-- Exchanging the families and vectors leaves the size unchanged. -/
lemma delta_symm (h : H.Across K) :
    size (H.delta K u v) = size (K.delta H v u) := by
  unfold size
  congr 2
  refine sum_congr rfl fun a _ => ?_
  rw [delta,delta,h.lump,h.symm.lump,flip_sub]

/-- The two-vector size controls mismatch at their midpoint. -/
theorem midpoint (h : H.Across K) :
    √(N₂ (H.miss K *ᵥ ((1/2:ℝ) • (u+v)))) ≤ size (H.delta K u v) := by
  rw [size_delta]
  exact sqrt_le_sqrt ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (h.dualtest u v))

/-! Dinur/paper/costdirect.tex eq:twosquare. Compare two successful
decoders on the two full vectors. Do not move a decoder past a
measurement on its own side. -/
section
variable [DecidableEq ι] (F G : Stack A ι) (hk : H.Across K)
  (hf : F.S = 1) (hg : G.S = 1) (gk : G.Across K)

include hk hf hg gk

/-- Decompose the two-success discrepancy through the intermediate readouts. -/
lemma link :
    H.delta K u v =
      (fun a => K.S *ᵥ H.delta F u u a)+
      (fun a => (H.S*K.S) *ᵥ F.delta G u v a)+
      (fun a => H.S *ᵥ G.delta K v v a) := by
  funext a
  simp only [Pi.add_apply,delta,hf,hg,Matrix.mul_one,Matrix.one_mul,
    hk.lump,gk.lump,mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,← hk.both]
  abel

/-- Each transcript is charged on its own vector and the central cost on the comparison of the
two actual full measurements. -/
theorem two_success (hu : H.Across F) :
    √(N₂ (H.miss K *ᵥ ((1/2:ℝ) • (u+v)))) ≤
    √(N₂ (H.miss F *ᵥ u))+√(F.dist G u v/2)+√(N₂ (G.miss K *ᵥ v)) := by
  refine (midpoint H K u v hk).trans ?_
  rw [link H K u v F G hk hf hg gk,← delta_self H F u hu,← delta_self G K v gk,
    ← size_delta F G u v]
  exact (size_add _ _).trans (add_le_add
    ((size_add _ _).trans (add_le_add (size_cut K.total _) (size_cut hk.alive _)))
    (size_cut H.total _))

end

/-! Dinur/paper/costdirect.tex, last claim on the full vector.
Compare on the midpoint, then pay only half of the displacement (sec:direct). -/
variable (m : ι → ℂ)

/-- Move the mismatch estimate to the second vector at half the displacement cost. -/
theorem to_second (hk : H.Across K) :
    √(N₂ (H.miss K *ᵥ v)) ≤ size (H.delta K m v)+√(N₂ (m-v))/2 := by
  let p := (1/2:ℝ) • (m+v)
  have hp : v-p = (1/2:ℝ) • (v-m) := by unfold p; module
  have e := vector_add (H.miss K *ᵥ p) (H.miss K *ᵥ (v-p))
  rw [← mulVec_add,add_comm p,sub_add_cancel] at e
  refine (sqrt_le_iff.mpr ⟨by positivity,e⟩).trans ?_
  refine add_le_add (midpoint H K m v hk) ((sqrt_le_sqrt (hk.mismatch.contract _)).trans ?_)
  rw [hp,sq_scale,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2),flip_sub]
  exact le_of_eq (by ring)

variable [DecidableEq ι] (B F : Stack A ι)
  (hb : B.S = 1) (hf : F.S = 1) (hk : K.S = 1)
include hb hf hk

/-- Connect the last claim through midpoint readouts to the comparison on separate vectors. -/
lemma last_link :
    H.delta K m v =
      H.delta B m m+
      (fun a => H.S *ᵥ B.delta F m m a)+
      (fun a => H.S *ᵥ (F.E a *ᵥ (m-u)))+
      (fun a => H.S *ᵥ F.delta K u v a) := by
  funext a
  simp only [Pi.add_apply,delta,hf,hb,hk,Matrix.mul_one,Matrix.one_mul,
    mulVec_sub,mulVec_mulVec]
  abel

/-- B is the independent line, F the inspected line, and K the complete opposite full readout. H
is the successful decoder for the first side. -/
theorem last_vector (h₁ : H.Across K) (h₂ : H.Across B) (h₃ : B.Across F) :
    √(N₂ (H.miss K *ᵥ v)) ≤
    √(N₂ (H.miss B *ᵥ m))+√(N₂ (B.miss F *ᵥ m))+
    (1/2+1/√2)*√(N₂ (m-u))+√(F.dist K u v/2)+√(N₂ (u-v))/2 := by
  have h : size (H.delta K m v) ≤
      √(N₂ (H.miss B *ᵥ m))+√(N₂ (B.miss F *ᵥ m))+
        √(N₂ (m-u))/√2+√(F.dist K u v/2) := by
    rw [last_link H K u v m B F hb hf hk,← delta_self H B m h₂,← delta_self B F m h₃,
      ← size_delta F K u v]
    refine (size_add _ _).trans (add_le_add ?_ (size_cut H.total _))
    refine (size_add _ _).trans (add_le_add ?_ ((size_cut H.total _).trans (size_move F _)))
    exact (size_add _ _).trans (add_le_add_right (size_cut H.total _) _)
  refine (to_second H K v m h₁).trans ?_
  rw [div_eq_mul_one_div (√(N₂ (m-u))) (√2)] at h
  linarith only [h,triangle m u v]

end Stack

/-! Dinur/paper/costdirect.tex eq:twosquare, costreuse.tex. The two
success costs are charged on the true full marginals. Only the RMS of
their two transcript errors enters the result. -/

namespace Stack
variable {A ι : Type} [Fintype A] [Fintype ι]
  (H K : Stack A ι) (u v : ι → ℂ)

/-- Interchanging players preserves the mismatch projection. -/
lemma miss_symm (h : H.Across K) : H.miss K = K.miss H := by
  rw [miss,miss,live,live,h.both,paired,paired]
  exact congrArg (_ - ·) (sum_congr rfl fun a _ => h a a)

/-- Interchanging players and vectors preserves the comparison distance. -/
lemma dist_symm (h : H.Across K) : H.dist K u v = K.dist H v u := by
  unfold dist
  refine sum_congr rfl fun a _ => ?_
  rw [h.lump,h.symm.lump,flip_sub]

variable {X Y B L : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [Fintype B] [Fintype L] [DecidableEq L] [DecidableEq ι]
  {κ : Type} [Fintype κ] [DecidableEq κ]
  {G : Game X Y A B} {t : Tariff} (b : Fees t)
  (S : Exposure G b.price ι κ) (x : X) (y : Y) (f : A → L) (g : B → L)

/-- The cross-test price covers half the dual comparison. -/
theorem cross (h : ∀ a c, G.V x y a c = true → f a = g c) :
    dual S x y f g/2 ≤ t.TB*HS.stageBill b S x y := by
  have hc := b.cross_cost
  rw [show t.k*t.TB = t.k/2*(2*t.TB) by ring] at hc
  have e := separate S x y f g h b.cross hc b.sep
  rw [show 2*t.TB/2=t.TB by ring,max_eq_right b.fee.2.1] at e
  unfold HS.stageBill
  linarith only [e]

end Stack

variable {Z : Type} [Fintype Z] (p : Draw Z)
  {a b d w : Z → ℝ} {R z : ℝ}

/-- Average both success discrepancies together with the cross error. -/
theorem mean_success (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 ≤ w i) (hr : 0 ≤ R)
    (hm : (p.E a+p.E b)/2 ≤ R^2) (he : p.E d ≤ z)
    (h : ∀ i, √(w i) ≤ √(a i)+√(d i)+√(b i)) :
    p.E w ≤ (2*R+√z)^2 := by
  have e := (((Draw.Pays.root p ha).add (Draw.Pays.root p hd)).add
    (Draw.Pays.root p hb)).covers hw h
  have h₁ : √(p.E a)+√(p.E b) ≤ 2*R := by
    apply le_of_sq_le_sq _ (by positivity)
    have hp := sq_nonneg (√(p.E a)-√(p.E b))
    rw [sub_sq,sq_sqrt (p.nn ha),sq_sqrt (p.nn hb)] at hp
    rw [add_sq,sq_sqrt (p.nn ha),sq_sqrt (p.nn hb)]
    linarith only [hp,hm]
  exact (sqrt_le_iff.mp (by linarith only [e,h₁,sqrt_le_sqrt he] :
    √(p.E w) ≤ 2*R+√z)).2

end

/-! Dinur/paper/costdirect.tex, last claim on the full vector.
Keep the P component inside the mixed-law decoder cost until splitting
off its square root, so P and the pilot receive their separate prices (sec:direct). -/
section
open Signal Image Moving Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1400000

variable {t : Tariff} {f : Fees t} (b : Tuning f) (e : Ledger)

/-- Root bound for the decoder loss in the mixed law. -/
def Ledger.radius (t : Tariff) := √(t.T*e.mixed)

/-- Subadditivity of the square root on nonnegative terms. -/
lemma root_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x+y) ≤ √x+√y := by
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [add_sq,sq_sqrt hx,sq_sqrt hy]
  linarith only [show 0 ≤ √x*√y by positivity]

namespace Tuning
include b

/-- Absorb the mixed-law feedback into the three terms of the last-claim price. -/
theorem combine : W.extra t*e.radius (t:=t)+b.p*√e.P+t.ar*√e.A ≤ e.last t := by
  have ht := t.pos.2.2.1.le
  have hp := e.pos.1
  have hi := W.mixWeights.1.le
  have hr := e.rest_nn
  have hx := mul_le_mul_of_nonneg_left (root_sum (mul_nonneg (mul_nonneg ht hi) hp)
    (mul_nonneg ht hr)) (W.extra_nn t)
  rw [sqrt_mul (mul_nonneg ht hi),sqrt_mul ht e.rest] at hx
  have hl := le_sqrt_of_sq_le b.left
  have hj : W.extra t*√t.T ≤ √t.dj := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt ht]
    exact b.right
  have h₁ := mul_le_mul_of_nonneg_right hl (sqrt_nonneg e.P)
  have h₂ := mul_le_mul_of_nonneg_right hj (sqrt_nonneg e.rest)
  unfold Ledger.radius Ledger.last Ledger.mixed
  rw [mul_add,← mul_assoc,sqrt_mul t.pos.2.2.2.1,sqrt_mul t.pos.2.2.2.2.1]
  linarith only [hx,h₁,h₂]

/-- Sum of the three last-readout payments, prior to any transcript losses. -/
theorem last_cost {Lp Dp La Da : ℝ}
    (hl : 0 ≤ Lp) (hd : 0 ≤ Dp) (ha : 0 ≤ La) (hv : 0 ≤ Da)
    (hp : e.P = t.k*Lp+Dp) (he : e.A = t.k*La+Da) :
    W.extra t*e.radius (t:=t) +
      (W.lineScale*√((1+1/(f.tp-1))*Lp+f.TP*Dp)+W.lineDrift*√Dp) +
      (√(f.g*f.TA*La+max (628/1000) (f.TA/2)*Da)+√((628/1000/2)*Da)) ≤
    e.last t := by
  have ht := f.shiftP.slope
  have hp' := b.pure.bound hl hd
    (add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr ht.le)))
    (f.pure.pos.trans f.pure.cost).le t.pos.1.le
  have ha' := b.last.bound ha hv (zero_lt_one.trans f.last.pos).le
    (le_max_of_le_left (by norm_num)) t.pos.1.le
  rw [← hp] at hp'
  rw [one_mul,← he] at ha'
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 628/1000/2)]
  refine le_trans ?_ (b.combine e)
  exact add_le_add (add_le_add_right ((add_le_add
    (mul_le_mul_of_nonneg_right b.scale (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right b.drift (sqrt_nonneg _))).trans hp') _)
    ((add_le_add_right (mul_le_mul_of_nonneg_right b.add (sqrt_nonneg _)) _).trans ha')

end Tuning

end

/-! Dinur/paper/costdirect.tex, last claim on the full vector.
Lift all five terms over the same mixture and use the cutoff once (sec:direct). -/
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

section
open Real

section

namespace W

/-- Pay for half the vector displacement with the separation bound. -/
lemma move_half {x y : ℝ} (h : x ≤ 1256/1000*y) :
    √x/2 ≤ √((628/1000/2)*y) := by
  have e := sqrt_le_sqrt (show x ≤ 2^2*((628/1000/2)*y) by linarith only [h])
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at e
  linarith only [e]

/-- Convert an endpoint motion allowance to the line drift coefficient. -/
lemma drift_le {x y : ℝ} (h : x ≤ (628/1000)/(1-s₀)*y) :
    (1/2+1/√2)*√x ≤ lineDrift*√y := by
  rw [lineDrift,mul_assoc,← sqrt_mul (by norm_num [s₀] : 0 ≤ (628/1000)/(1-s₀))]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (by positivity)

/-- Absorb the last-claim correction using the cutoff and line scale. -/
lemma cutoff_le {t : Tariff} {l x v : ℝ}
    (h : (1-cutoff)*l ≤ √2*lineCut*x+cutoff*((1+centerDrift t)*v)) :
    l+x ≤ extra t*v+lineScale*x := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr cutoff_range.2)
  conv_rhs => rw [extra,lineScale,mul_add (1-cutoff) _ (_*_),
    ← mul_assoc (1-cutoff) _ v,mul_div_cancel₀ _ (sub_pos.mpr cutoff_range.2).ne',
    ← mul_assoc (1-cutoff) _ x,mul_add (1-cutoff) 1,mul_div_cancel₀ _
      (sub_pos.mpr cutoff_range.2).ne']
  linarith only [h]

end W

variable {t : Tariff} {f : Fees t} (g : Tuning f) (e : Ledger)
  {Z : Type} [Fintype Z] (p : Draw Z)
  {w l m d a b : Z → ℝ} {Lp Dp La Da : ℝ}

include g in
/-- The common Z includes the independent opposite line used as an intermediate readout. No such
line must be sent on the A test. -/
theorem Tuning.last_mean (hl : 0 ≤ Lp) (hd : 0 ≤ Dp) (ha : 0 ≤ La) (hv : 0 ≤ Da)
    (hp : e.P = t.k*Lp+Dp) (he : e.A = t.k*La+Da)
    (hw : ∀ z, 0 ≤ w z) (hn : ∀ z, 0 ≤ l z ∧ 0 ≤ m z ∧ 0 ≤ d z ∧ 0 ≤ a z ∧ 0 ≤ b z)
    (hc : (1-W.cutoff)*√(p.E l) ≤ √2*W.lineCut*√((1+1/(f.tp-1))*Lp+f.TP*Dp)+
      W.cutoff*((1+W.centerDrift t)*e.radius (t:=t)))
    (hm : p.E m ≤ (1+1/(f.tp-1))*Lp+f.TP*Dp)
    (hd' : p.E d ≤ (628/1000)/(1-W.s₀)*Dp)
    (ha' : p.E a ≤ f.g*f.TA*La+max (628/1000) (f.TA/2)*Da)
    (hb : p.E b ≤ 1256/1000*Da)
    (h : ∀ z, √(w z) ≤ √(l z)+√(m z)+(1/2+1/√2)*√(d z)+√(a z)+√(b z)/2) :
    p.E w ≤ (e.last t)^2 := by
  have hl₁ := Draw.Pays.root p fun z => (hn z).1
  have hm₁ := (Draw.Pays.root p fun z => (hn z).2.1).cost (sqrt_le_sqrt hm)
  have hd₁ := ((Draw.Pays.root p fun z => (hn z).2.2.1).scale
    (by positivity : (0:ℝ) ≤ 1/2+1/√2)).cost (W.drift_le hd')
  have ha₁ := (Draw.Pays.root p fun z => (hn z).2.2.2.1).cost (sqrt_le_sqrt ha')
  have hb₁ := ((Draw.Pays.root p fun z => (hn z).2.2.2.2).divide
    (by norm_num : (0:ℝ) ≤ 2)).cost (W.move_half hb)
  have hu := (((((hl₁.add hm₁).cost (W.cutoff_le hc)).add hd₁).add ha₁).add hb₁).covers hw h
  exact (sqrt_le_iff.mp (hu.trans (by
    simpa only [add_assoc] using g.last_cost e hl hd ha hv hp he))).2

end

/-! Dinur/paper/costdirect.tex, local variance and midpoint motion.
Charge the actual separation of the two prompt vectors (sec:direct). -/
variable {X Y : Type} [Fintype X] [Fintype Y] {ι κ : Type} [Fintype ι] [Fintype κ]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s c : ℝ}
  (u : X → ι → ℂ) (v : Y → ι → ℂ)

/-- The coupled mean squared difference controls variation about the midpoint. -/
lemma midpoint_var (h : Coupled p q μ s) (hs : 0 ≤ s) :
    (1-s)*2*p.variation q u v (p.center q u v) ≤
    μ.E (fun z => N₂ (u z.1-v z.2)) := by
  have e := h.ip_upper u v
  have h₁ : 2*p.variation q u v (p.center q u v) =
      var p u+var q v + N₂ (p.mean u-q.mean v)/2 := by
    have ht := p.center_eq q u v
    rw [Draw.center,sq_scale,sq_plus] at ht
    rw [Draw.center,var,var,sq_sub]
    linarith only [ht]
  rw [mul_assoc,h₁]
  have he := mul_nonneg hs (sq_nonnegative (p.mean u-q.mean v))
  have he' := sq_nonnegative (p.mean u-q.mean v)
  rw [sq_sub] at he he'
  simp only [sq_sub,μ.sub,μ.add,μ.scale,h.left (fun x => N₂ (u x)),
    h.right (fun y => N₂ (v y))]
  unfold var at e ⊢
  linarith only [e,he,he']

/-- Translate the variation by the squared change of center. -/
theorem change_center (p : Draw X) (q : Draw Y) (C : ι → ℂ) :
    p.variation q u v C = p.variation q u v (p.center q u v)+N₂ (p.center q u v-C) := by
  rw [p.polarize,p.polarize q u v (p.center q u v),sub_self]
  simp [BridgeJoin.sq]

/-- A bounded center shift multiplies the midpoint spread by at most one plus its allowance. -/
theorem keep_center (p : Draw X) (q : Draw Y) {C : ι → ℂ}
    (h : N₂ (C-p.center q u v) ≤ c*p.variation q u v (p.center q u v)) :
    p.variation q u v C ≤ (1+c)*p.variation q u v (p.center q u v) := by
  rw [change_center u v p q C,Stack.flip_sub]
  linarith only [h]

variable {A B J : Type} [Fintype A] [Fintype B] [Nonempty X] [Nonempty Y]
  [DecidableEq ι] [DecidableEq κ] {G : Game X Y A B} {price : J → Penalty}
  (S : Exposure G price ι κ)

/-- Charge midpoint drift to the separation cost with the correlation divisor. -/
theorem local_drift (hc : separationPrice ∈ Set.range price)
    (h : Coupled p q μ s) (hs : 0 ≤ s) (hs' : s < 1) :
    p.variation q S.u S.v (p.center q S.u S.v) ≤
      (628/1000)/(1-s)*E₂ μ S.D := by
  have e := (midpoint_var S.u S.v h hs).trans (μ.mono fun z => S.separation hc z.1 z.2)
  rw [μ.scale] at e
  rw [div_mul_eq_mul_div,E₂,le_div_iff₀ (sub_pos.mpr hs')]
  linarith only [e]

end

/-! Dinur/paper/costdirect.tex eq:dualtest. Group any subset of a
decoder's outcomes by a predicted field element. -/
namespace Stack

section
open BridgePath

variable {A G ι : Type} [Fintype A] [Fintype G] [Fintype ι]
  [DecidableEq ι] [DecidableEq A]
  (P : Projectors G ι) (ok : G → Bool) (f : G → A)

/-- The failed labels do not contribute to any entry. -/
def predict : Stack A ι where
  E a := BridgeWalsh.select P fun u => ok u && decide (f u = a)
  orth _ := HS.choose_orth _ _
  disjoint a b h := by
    apply BridgeWalsh.proj_ext P
    intro u
    rw [Matrix.mul_assoc,select_apply,Matrix.zero_mul]
    split
    · rename_i he
      have h' := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp he).2
      rw [select_apply]
      simp [h',Ne.symm h]
    · rw [Matrix.mul_zero]

omit [Fintype A] in
/-- A predicted effect retains exactly the successful fine outcomes with its label. -/
lemma predict_at (a : A) (u : G) :
    (predict P ok f).E a*P.E u =
      if ok u ∧ f u = a then P.E u else 0 := by
  simp only [predict,select_apply,Bool.and_eq_true,decide_eq_true_eq]

/-- The support of the predictions equals the successful decoder outcomes. -/
theorem predict_sum : (predict P ok f).S = BridgeWalsh.select P ok := by
  apply BridgeWalsh.proj_ext P
  intro u
  rw [S,Matrix.sum_mul,select_apply,sum_eq_single (f u)]
  · simp [predict_at]
  · intro b _ h
    rw [predict_at,if_neg (fun e => h e.2.symm)]
  · simp

/-- Keeping every outcome gives the complete grouped readout. -/
lemma all_labels :
    predict P (fun _ => true) f = complete (HS.coarse P f) := by
  have h : (predict P (fun _ => true) f).E = (complete (HS.coarse P f)).E := by
    funext a
    apply BridgeWalsh.proj_ext P
    intro u
    simp only [predict_at,complete,HS.coarse_fine,true_and]
  cases he : predict P (fun _ => true) f
  cases hf : complete (HS.coarse P f)
  rw [he,hf] at h
  simp only [Stack.mk.injEq]
  exact h

/-- A prediction without a failure event has full support. -/
lemma predict_true : (predict P (fun _ => true) f).S = 1 := by
  rw [all_labels,complete_S]

/-- Projecting onto success keeps a successful effect and sends the other effects to zero. -/
theorem predict_select (u : G) :
    (predict P ok f).S*P.E u = if ok u then P.E u else 0 := by
  rw [predict_sum,select_apply]

end

/-! Dinur/paper/costdirect.tex, resolve the two successful labels on
their actual joint law. Failure on either side contributes zero (sec:direct). -/
variable {A G H ι κ : Type} [Fintype A] [Fintype G] [Fintype H] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq A]
  (P : Projectors G ι) (Q : Projectors H κ) (s : G → Bool) (t : H → Bool)
  (f : G → A) (g : H → A)

/-- Joint projection onto unequal successful predictions. -/
def mismatch :=
  miss (predict P s f).onLeft (predict Q t g).onRight

/-- The disagreement event is an orthogonal projection. -/
lemma mismatch_orth : Orth (mismatch P Q s t f g) :=
  (tensor_across (predict P s f) (predict Q t g)).mismatch

/-- Characterize simultaneous success on one pair of fine outcomes. -/
lemma live_at (i : G) (j : H) :
    live (predict P s f).onLeft (predict Q t g).onRight*(P.E i ⊗ₖ Q.E j) =
      if s i ∧ t j then P.E i ⊗ₖ Q.E j else 0 := by
  rw [live,left_S,right_S,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    ← mul_kronecker_mul,predict_select,predict_select]
  by_cases a : s i <;> by_cases b : t j <;> simp [a,b]

/-- Characterize simultaneous success with equal predictions on one outcome pair. -/
lemma paired_at (i : G) (j : H) :
    paired (predict P s f).onLeft (predict Q t g).onRight*(P.E i ⊗ₖ Q.E j) =
      if s i ∧ t j ∧ f i = g j then P.E i ⊗ₖ Q.E j else 0 := by
  simp only [paired,onLeft,onRight,Matrix.sum_mul,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,predict_at]
  rw [sum_eq_single (f i)]
  · by_cases a : s i <;> by_cases b : t j <;> by_cases c : f i = g j <;>
      simp [a,b,c]
    simp [Ne.symm c]
  · intro a _ h
    rw [if_neg (fun e => h e.2.symm),zero_kronecker]
  · simp

/-- Boolean test that both predictions succeed and differ. -/
def disagree (i : G) (j : H) := s i && t j && decide (f i ≠ g j)

/-- Identify the mismatch projection with selection by the disagreement predicate. -/
theorem mismatch_projection :
    mismatch P Q s t f g = BridgeWalsh.select (BridgeWalsh.product P Q)
      (fun z => disagree s t f g z.1 z.2) := by
  apply BridgeWalsh.proj_ext (BridgeWalsh.product P Q)
  rintro ⟨i,j⟩
  rw [select_apply,mismatch,miss,Matrix.sub_mul]
  simp only [BridgeWalsh.product,live_at,paired_at,disagree]
  by_cases a : s i <;> by_cases b : t j <;> by_cases c : f i = g j <;> simp [a,b,c]

/-- The squared norm in the mismatch projection is the joint disagreement mass. -/
theorem mismatch_event (u : ι × κ → ℂ) :
    N₂ (mismatch P Q s t f g *ᵥ u) = event u P Q (disagree s t f g) := by
  rw [(mismatch_orth P Q s t f g).energy,mismatch_projection]
  simp only [BridgeWalsh.select,Fintype.sum_prod_type,event,sum_mulVec,ip_sum_r]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rfl
  · simp [ip]

end Stack

end MIPStar.GapFormal.ScalePrice

/-! Dinur/paper/costdirect.tex eq:Efull and eq:twosquare. Use the same
full marginal for the terminal, initial and prefix measurements. -/
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
open ScalePrice
local notation "N₂" => BridgeJoin.sq

variable {F A B : Type} [Fintype A] [Fintype B] [DecidableEq ι] [DecidableEq κ]
  (P : Projectors A ι) (Q : Projectors B κ) (u : ι × κ → ℂ)

/-- A single rectangular block has the energy of the joint outcome. -/
lemma pair_sq (a : A) (b : B) :
    sqF (P.E a*rect u*(flipped Q).E b) = pair u (P.E a) (Q.E b) := by
  rw [flipped,← rect_mul,rect_sq]
  exact BridgeWalsh.proj_sq P Q (a,b) u

/-- The left-oriented matrix mass is the actual vector event mass. -/
theorem mass_left (b : A → B → Bool) :
    mass P (flipped Q) (rect u) b = event u P Q b := by
  simp only [mass,pair_sq,event]

/-- Transposing the state gives the event with its arguments exchanged. -/
theorem mass_right (b : B → A → Bool) :
    mass Q (flipped P) (rect u)ᵀ b = event u P Q (fun i j => b j i) := by
  rw [← mass_left,mass,mass,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rw [← transpose_sq (P.E i*rect u*(flipped Q).E j)]
    simp only [flipped,Matrix.transpose_mul,transpose_transpose,Matrix.mul_assoc]
  · rfl

variable [Fintype F] [DecidableEq F] (f : A → F) (g : B → F)

/-- Identify left full-claim failure with the energy of its mismatch projection. -/
theorem fail_left (t : B → Bool) :
    mass P (flipped Q) (rect u) (fails t f g) =
      N₂ (Stack.mismatch P Q (fun _ => true) t f g *ᵥ u) := by
  rw [mass_left,Stack.mismatch_event]
  congr 1
  funext i j
  by_cases e : f i = g j
  · simp [Stack.disagree,fails,e]
  · simp [Stack.disagree,fails,e,Ne.symm e]

/-- Identify right full-claim failure using the transposed mismatch. -/
theorem fail_right (s : A → Bool) :
    mass Q (flipped P) (rect u)ᵀ (fails s g f) =
      N₂ (Stack.mismatch P Q s (fun _ => true) f g *ᵥ u) := by
  rw [mass_right,Stack.mismatch_event]
  congr 1
  funext i j
  simp only [Stack.disagree,fails,Bool.and_true]

end MIPStar.GapFormal.HS
