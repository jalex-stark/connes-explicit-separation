import Connes.GapFormal.RawFloor

/-! costreuse.tex and costweighted.tex, eq:jointM. Convert ordinary full-line loss to the
terminal reserve. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real Decoder

variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Fault

variable [DecidableEq F] (S H : Scan F ι) (s : Slots e L T)
  (Q : L → Projectors B ι) (f : L → T → B → F)
open Hash

/-- Compare the raw quadratic bound with the terminal coefficients. -/
lemma scalar {x y z : ℝ} (a : 0 ≤ y) (b : y ≤ x)
    (c : (1-1/262144)*z ≤ 5*x - 4*y) :
    z ≤ (Fee.s*(1-Fee.m))*x - (K₀*(1-Fee.m)^2)*y := by
  norm_num [Fee.s,Fee.m,K₀,Fee.scale,chi,numerator,Scan.denominator,Prism.factor]
  linarith only [a,b,c]

/-- Expand the reserve when both loss arguments coincide. -/
lemma reserve_identity (X : Op ι) :
    Fee.s • X - Channel.reserve X X =
      (Fee.s*(1-Fee.m)) • X - (K₀*(1-Fee.m)^2) • X^2 := by
  have h : X-Fee.m • X = (1-Fee.m) • X := by rw [sub_smul,one_smul]
  rw [Channel.reserve,h,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
    ← pow_two,mul_assoc K₀,← pow_two]
  module

/-- Use ordinary failure for both losses in the joint leakage bound. -/
theorem order (p : Oppose S H) (g : H.lines = e.lines)
    (k : ∀ w i, H.P (s.atPt w i) (s.prompt w i) = HS.coarse (Q w) (f w i))
    (h : ∀ w, free S (Q w)) :
    lossOp S ≤ Fee.s • ordinary S H - Channel.reserve (ordinary S H) (ordinary S H) := by
  have a := ordinary_pos S H p
  have b := a.posSemidef.isHermitian.eq
  rw [reserve_identity]
  apply form_le (lossOp_pos S).posSemidef.isHermitian.eq
    (by rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,conjTranspose_pow,
      star_trivial,star_trivial,b])
  intro v
  rw [lossOp_form,sub_mulVec,ip_sub_r,smul_mulVec,smul_mulVec,ip_smul_r,ip_smul_r,form_sq b]
  exact scalar (sq_nonnegative _) (Leakage.effect v a (ordinary_le S H p))
    (ceiling S H s Q f v g k h)

/-! costfirst.tex. Feed a repeated ordinary view into costweighted.tex eq:bothprice. -/
local notation "O" => (ordinary S H)
local notation "C" => (Channel.variance (primary H))

omit [DecidableEq F] in
/-- Verify the joint spectral hypotheses with the repeated ordinary view. -/
lemma joint (p : Oppose S H) (b : lossOp S ≤ Fee.s • O - Channel.reserve O O) :
    Channel.Joint O O C C (spent S) (D S (spent S)) := by
  have v := main_valid S H p
  have eq : 1-O = valueOp S (primary H) := sub_sub_cancel _ _
  refine ⟨ordinary_pos S H p,(ordinary_le S H p).trans ?_,ordinary_pos S H p,
    ordinary_le S H p,v.var_pos,?_,?_,spent_pos S,spent_le S,keep_comm S _ v,?_,?_⟩
  · simpa only [one_smul] using smul_le_smul_of_nonneg_right
      (by norm_num [Fee.ε,Fee.scale,Fee.m,chi] : (1:ℝ) ≤ 1+Fee.ε)
      (zero_le_one : (0:Op ι) ≤ 1)
  · simpa only [sub_self,zero_pow (by norm_num : 2 ≠ 0),smul_zero,add_zero,one_smul]
      using smul_le_smul_of_nonneg_right m_lt.le v.var_pos
  · rw [eq]
    exact sub_le_sub le_rfl (view_square S _ v.herm v.remote)
  · rw [eq]
    exact (next_step S _ v).trans (add_le_add (add_le_add
      (smul_le_smul_of_nonneg_left b (sub_nonneg.mpr alpha_lt.le)) le_rfl) le_rfl)
  · rw [eq]
    exact open_first S _ v

/-- Price the spent effect using ordinary loss with the variance credit. -/
theorem full (p : Oppose S H) (g : H.lines = e.lines)
    (k : ∀ w i, H.P (s.atPt w i) (s.prompt w i) = HS.coarse (Q w) (f w i))
    (h : ∀ w, free S (Q w)) :
    D S (spent S) ≤ (2*qP+qJ) • O - credit • C := by
  have j := joint S H p (order S H s Q f p g k h)
  refine (j.bothprice (main_valid S H p).var_pos.posSemidef.isHermitian.eq
    (D_pos S _ (spent_pos S)).posSemidef.isHermitian.eq).trans ?_
  rw [← sub_smul]
  exact sub_le_sub (smul_le_smul_of_nonneg_right (by
    norm_num [Fee.c,Fee.d,Fee.s,Fee.m,Fee.scale,Fee.r,lam,β,qP,qJ,chi,
      numerator,Scan.denominator,Prism.factor]) (ordinary_pos S H p)) le_rfl

end Fault

/-! costfirst.tex and costgrove.tex eq:largeractive. Single-branch active comparison. -/
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}
  (M : Instruments F ι) (N : Instruments F κ)
  (d : Review s N f B) (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

section

/-- Sum the raw active inequalities before estimating the mixed term. -/
theorem all_active :
    loss ≤ gapCost v (S₁) (S₂) + (∑ a, moving v N d m.E a) +
      (∑ a, moving v N d m.U a)/2 + 2*err*√loss*fullD := by
  have g := sum_le_sum (s:=univ) fun a _ =>
    (d.screen ι a).active (weight v (m.U a)) (weight v (m.E a)) err_pos.le
  simp only [sum_add_distrib,← Finset.sum_div, mul_assoc,← Finset.mul_sum] at g
  have p := sum_sqrt_mul_sqrt_le univ (miss_nn v N d m.E) (miss_nn v N d m.U)
  have k := p.trans (mul_le_mul_of_nonneg_left (active_transfer v M N d m) (sqrt_nonneg _))
  have l := mul_le_mul_of_nonneg_left k (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) err_pos.le)
  rw [← actual_bad v M N d m] at l ⊢
  have b := drift_bound v M N d m
  unfold miss moving driftSum at *
  linarith only [b,l,g]

/-- Total raw variation is nonnegative. -/
lemma move_nn (T : A → Op ι) : 0 ≤ ∑ a, moving v N d T a :=
  sum_nonneg fun _ _ => var_nn _ _
/-- Use the retained effect to pay for both raw stacks of variations. -/
theorem moved :
    (∑ a, moving v N d m.E a) + (∑ a, moving v N d m.U a)/2 ≤
      (√(2*pair v m.N V₂)+√(3/2)*tipEdge*fullD)^2 := by
  have a := moving_cost v N d m.E
  have b := moving_cost v N d m.U
  simp only [Player.gram_E,actual_bad] at a
  simp only [Player.gram_U,m.sumT] at b
  have p := Player.primary_pos (S₂)
  refine stacked tipEdge_nn (move_nn ..) (move_nn ..) (pair_nn v m.good_pos p)
    (pair_nn v m.P_pos p) (by positivity) ?_ ?_ (retained_pair v M N m)
  · exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sqrt_nonneg _)) tipEdge_nn))
  · exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (active_transfer v M N d m) tipEdge_nn))
include d
/-- Obtain the raw active estimate in one orientation. -/
theorem one_active :
    √loss ≤ √(work v M N m) + tip*fullD := by
  refine square_active err_pos tipEdge_nn (bad_pos ..) (pair_nn v m.N_pos (Player.primary_pos _))
    (by positivity) (gap_nn v M N) ?_
  linarith only [all_active v M N d m,moved v M N d m]

/-- Combine the two orientations with a common feedback slope. -/
theorem active_both (a : Review s M f B) :
    (1-slope)*√(err₂ v m n) ≤
      √(2*e.rawP M N v) + slope*√(fail₂ v m n) := by
  have g := combine_two (work_nn v M N m) (work_nn (reverse v) N M n)
    (bad_pos ..) (bad_pos ..) (pair_nn v m.failure_pos zero_le_one)
    (pair_nn (reverse v) n.failure_pos zero_le_one) tip_nn
    (one_active v M N d m) (one_active (reverse v) N M a n)
  rw [active_split,flip_pair] at g
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left tip_cap _) (sqrt_nonneg _)).trans
    (g.trans (add_le_add (sqrt_le_sqrt (sub_le_self _
      (mul_nonneg (by norm_num) (vW_nn v M N m n))))
        (mul_le_mul_of_nonneg_right tip_cap (sqrt_nonneg _))))

end

/-! Average the repeated ordinary view over the two orientations (sec:intermediate). -/

/-- Equal outcome operators identify projective measurements. -/
lemma same_projectors (P R : Projectors B ι) (h : ∀ i, P.E i = R.E i) : P = R := by
  cases P
  cases R
  simp only at h
  congr
  exact funext h

variable (a : Probe s M B) (b : Probe s N B)
include b in
/-- Compute the one-sided price for the actual raw comparison. -/
lemma oriented :
    midM v (scan e M) + Fee.d*midV v (scan e M) +
      credit*inputV (reverse v) (scan e N) ≤
    (2*qP+qJ)*e.rawP M N v := by
  have h (w : L) (i : T) :
      ((BR).reader (scan e N)).P (s.atPt w i) (s.prompt w i) =
        HS.coarse ((BR).pvm (b.Q w)) (b.read w i) := by
    change (BR).pvm ((scan e N).P (s.atPt w i) (s.prompt w i)) = _
    rw [b.observed]
    apply same_projectors
    intro c
    simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Actor.pvm,map_sum]
    exact sum_congr rfl fun j _ => by split <;> simp
  have g := to_forms (Fault.full ((AL).reader (scan e M)) ((BR).reader (scan e N)) s
    (fun w => (BR).pvm (b.Q w)) b.read (Actor.opposed _ _ _ _ Actor.apart) rfl h
    (fun _ _ _ _ _ => (Actor.apart _ _).symm)) v
  rw [Actor.spent_op,Actor.D_op,left_form,spent_trace,sub_mulVec,
    smul_mulVec,smul_mulVec,ip_sub_r,ip_smul_r,ip_smul_r,Actor.var_op,right_form] at g
  unfold midM midV inputV
  apply le_sub_iff_add_le.mp
  rw [← primary_score]
  exact g

include a b in
/-- Average the raw price with the two roles exchanged. -/
theorem average :
    mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N ≤
      qP*(2*e.rawP M N v) + (qJ/2)*(2*e.rawP M N v) := by
  have u := oriented v M N b
  have c := oriented (reverse v) N M a
  rw [turnP,show reverse (reverse v) = v from rfl] at c
  unfold mBar cBar vBar
  linarith only [u,c]

/-- Obtain both raw physical failure and successful prediction bounds. -/
theorem estimates (a : Review s M f B) (b : Review s N f B)
    (g : ScoreBound m) (h : ScoreBound n) :
    fail₂ v m n ≤ 2*21^2*e.rawP M N v ∧
    (1-slope)*√(err₂ v m n) ≤ √(2*e.rawP M N v) + slope*√(fail₂ v m n) := by
  have z := active_both v M N b m n a
  exact ⟨failure v M N m n (receipt m g a.travel a.moves)
    (receipt n h b.travel b.moves) (average v M N a.toProbe b.toProbe) z,z⟩

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
