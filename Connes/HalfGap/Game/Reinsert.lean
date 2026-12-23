import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Sharp
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Support
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.WideCoarse

/-! Restore the incoming readout, allowing the test to depend on the challenge. -/
noncomputable section
namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
variable (D : Projectors P κ) (Y : Matrix κ ι ℂ) (t : ℝ)
local notation "G" => matchPart C D Y
local notation "K" => missing C D Y

omit [DecidableEq P] in
lemma grouped (l : P → A) (R : A → Op ι) :
    ∑ a, sqF (G*(coarse C l).E a*R a) = ∑ i, sqF (D.E i*Y*C.E i*R (l i)) := by
  have e := group_array D l (fun a => G*(coarse C l).E a*R a)
  simp only [← Matrix.mul_assoc,matchLeft] at e
  have hi (i : P) : D.E i*Y*C.E i*(coarse C l).E (l i) = D.E i*Y*C.E i := by
    rw [Matrix.mul_assoc _ (C.E i),fine_coarse,if_pos rfl]
  have ha (a : A) : (coarse D l).E a*G*(coarse C l).E a = G*(coarse C l).E a := by
    rw [matchCoarse,Matrix.mul_assoc,(coarse C l).proj]
  simpa only [ha,hi] using e

omit [DecidableEq P] in
lemma reinsert (l : P → A) (R : A → Op ι) (hr : ∀ a, Orth (R a)) (a : A) :
    sqF (G*(coarse C l).E a*R a) ≤ (√(sqF (Y*(coarse C l).E a*R a))+
      √(sqF ((coarse D l).E a*K*(coarse C l).E a)))^2 := by
  have e := pay_diff (G*(coarse C l).E a*R a) ((coarse D l).E a*Y*(coarse C l).E a*R a)
  have b : (coarse D l).E a*Y*(coarse C l).E a-G*(coarse C l).E a =
      (coarse D l).E a*K*(coarse C l).E a := by
    rw [missing,Matrix.mul_sub,Matrix.sub_mul,matchCoarse,Matrix.mul_assoc G,
      (coarse C l).proj]
  rw [← Matrix.sub_mul,b] at e
  refine e.trans ?_
  gcongr
  · rw [Matrix.mul_assoc ((coarse D l).E a),Matrix.mul_assoc ((coarse D l).E a)]
    exact proj_left (orth _ _) _
  · exact proj_right (hr _) _
variable (L : Z → Projectors A κ) {U : Z → A → Op ι}

omit [DecidableEq P] in
lemma side_change (hu : ∀ z a, Orth (U z a)) :
    √(μ.E (fun z => ∑ a, sqF (Y*(coarse C (f z)).E a*U z a))) ≤
      √(prior Y L μ U)+√(2*lost C Y L μ f) := by
  rw [prior,lost,← Draw.scale]
  apply Draw.triangle _ (fun z => sum_nonneg fun a _ => sqF_nn _)
    (fun z => mul_nonneg (by norm_num) (wrong_nn _ _ _))
  intro z
  exact (sqrt_le_iff.mp (incoming_change (L z) (coarse C (f z)) Y (U z) (hu z))).2

lemma restore (hf : Collision μ f δ) (hd : 0 ≤ δ) (hu : ∀ z a, Orth (U z a)) :
    √(μ.E (fun z => ∑ a, sqF (G*(coarse C (f z)).E a*U z a))) ≤
      √(prior Y L μ U)+√δ*√(sqF K)+√2*√(lost C Y L μ f) := by
  have b := stack_triangle μ (fun z a => sqF_nn _) (fun z a => sqF_nn _)
    (fun z a => reinsert C D Y (f z) (U z) (hu z) a)
  have p := crash C D (missing_block C D Y) hf hd
  rw [add_right_comm,← sqrt_mul hd,← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact b.trans (add_le_add (side_change C Y L hu) (sqrt_le_sqrt p))
end MIPStar.GapFormal.HS.Fine
end

/-! Charge corrected matching blocks and residual blocks separately. -/

noncomputable section

namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
variable {R U : Z → A → Op ι}

def liftTest (H B : Type) (U : Z → A → Op ι) (z : Z × H) (a : A × B) := U z.1 a.1

/-- Relative root charge, averaged before revealing the incoming multiplier. -/
def Hit (μ : Draw Z) (f : Z → P → A) (R U : Z → A → Op ι) (δ : ℝ) : Prop :=
  ∀ i {τ : Type} [Fintype τ] (V : Matrix τ ι ℂ),
    μ.E (fun z => sqF (V*R z (f z i))) ≤ δ*μ.E (fun z => sqF (V*U z (f z i)))

namespace Hit
variable (h : Hit μ f R U δ) (hd : 0 ≤ δ) (hu : ∀ z a, Orth (U z a))
include h

include hd hu in
omit [DecidableEq κ] [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] in
lemma basic (i : P) (V : Matrix κ ι ℂ) :
    μ.E (fun z => sqF (V*R z (f z i))) ≤ δ*sqF V := by
  have a := μ.mono fun z => proj_right (hu z (f z i)) V
  rw [μ.const] at a
  exact (h i V).trans (mul_le_mul_of_nonneg_left a hd)

include hd hu in
lemma rare (hr : ∀ z a, Orth (R z a)) : Rare μ f R δ := by
  intro i V
  have e := h.basic hd hu i Vᴴ
  rw [adj] at e
  refine le_trans ?_ e
  apply μ.mono
  intro z
  rw [← adj (R z (f z i)*V),conjTranspose_mul,(hr _ _).star]
variable (D : Projectors P κ) (Y : Matrix κ ι ℂ)
  (L : Z × H → Projectors (A × B) κ)
local notation "G" => matchPart C D Y

include hd hu in
lemma residual (hf : Collision μ f δ) (hg : Collision ν g χ) (hc : 0 ≤ χ)
    (hr : ∀ z a, Orth (R z a)) :
    (μ.product ν).E (corrected C L f g R Y) ≤ (δ+√(2*(χ*δ)))*sqF Y := by
  rw [add_mul]
  refine (coherent C Y hf hg hd hc hr (h.rare hd hu hr) L).trans
    (add_le_add_left ?_ _)
  rw [μ.sum]
  conv_rhs => rhs; rw [← resolve_r C Y]
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => h.basic hd hu i _

lemma match_cost (ν : Draw H) (g : H → P → B) :
    (μ.product ν).E (corrected C L f g R G) ≤
      δ*(μ.product ν).E (fun z => ∑ a, sqF (G*(coarse C (jointLabel f g z)).E a*
        liftTest H B U z a)) := by
  have e (z : Z × H) : corrected C L f g R G z ≤
      ∑ a, sqF (G*(coarse C (jointLabel f g z)).E a*liftTest H B R z a) := by
    unfold corrected
    refine sum_le_sum fun a _ => ?_
    simp only [liftTest,Matrix.mul_assoc]
    exact proj_left (orth _ _) _
  refine ((μ.product ν).mono e).trans ?_
  simp only [grouped,Draw.product_E,liftTest,jointLabel,Draw.const,μ.sum,Finset.mul_sum]
  exact sum_le_sum fun i _ => h i _
end Hit
end MIPStar.GapFormal.HS.Fine
end

/-! The prefix price on the original spaces with a shortened incoming claim. -/

noncomputable section

namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
variable (L : Z × H → Projectors (A × B) κ) (Y : Matrix κ ι ℂ)
  {R U : Z → A → Op ι} {t v : ℝ}
local notation "η" => lost C Y L (μ.product ν) (jointLabel f g)
local notation "m" => prior Y L (μ.product ν) (liftTest H B U)

def prefixPrice (δ χ v : ℝ) :=
  √δ*(√2+√(χ*δ)*v)+v*√(δ+√(2*(χ*δ)))

lemma Hit.supported (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) (hr : ∀ z a, Orth (R z a)) (hu : ∀ z a, Orth (U z a))
    (e : Hit μ f R U δ) (hv : 0 ≤ v) (hv' : 1 ≤ v^2*margin t (χ*δ))
    {D : Projectors P κ} (h : Buffer C D Y t) :
    √((μ.product ν).E (corrected C L f g R Y)) ≤ √δ*√m+prefixPrice δ χ v*√η := by
  have hy := h.controls L (hf.product hg hc) (mul_nonneg hc hd) hv hv'
  have hm := restore C D Y L (hf.product hg hc) (mul_nonneg hc hd)
    (show ∀ z a, Orth (liftTest H B U z a) from fun z a => hu z.1 a.1)
  apply Moor.prefix_step (sqrt_nonneg _) (sqrt_nonneg _) (sqrt_nonneg _) hy hm
  have h₁ := e.match_cost C D Y L ν g
  have h₂ := e.residual C hd hu (missing C D Y) L hf hg hc hr
  rw [← sqrt_mul hd,← sqrt_mul (by positivity : 0 ≤ δ+√(2*(χ*δ)))]
  exact (corrected_sum C L f g μ ν R Y (matchPart C D Y) (missing C D Y)
    (by rw [missing,add_comm,sub_add_cancel])).trans
    (add_le_add (sqrt_le_sqrt h₁) (sqrt_le_sqrt h₂))
open ScalePrice.First.Arc
variable [Nonempty A] [Nonempty B]

omit [DecidableEq ι] in
lemma on_grow (l : Dilation P κ κ) (Q : Projectors (A × B) κ) (a : A × B)
    (W : Op ι) :
    sqF ((grow l Q).E a*(l.W*Y)*W) = sqF (Q.E a*Y*W) := by
  rw [grow_action,Matrix.mul_assoc l.W,lift_sq]

theorem Hit.packed [Nonempty P] (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) (hr : ∀ z a, Orth (R z a)) (hu : ∀ z a, Orth (U z a))
    (e : Hit μ f R U δ) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hv : 0 ≤ v) (hv' : 1 ≤ v^2*margin t (χ*δ)) :
    √((μ.product ν).E (corrected C L f g R Y)) ≤ √δ*√m+prefixPrice δ χ v*√η := by
  obtain ⟨l⟩ := BridgePVM.dilation P κ κ
  obtain ⟨D,h⟩ := optimum C Y l
  have b := e.supported C (fun z => grow l (L z)) (l.W*Y) hf hg hd hc hr hu hv hv'
    (D:=D) ⟨h,ht',ht⟩
  have k (z : Z × H) (a : A × B) (V W : Op ι) :
      sqF ((grow l (L z)).E a*(l.W*Y)*V*W) = sqF ((L z).E a*Y*V*W) := by
    rw [Matrix.mul_assoc _ V,Matrix.mul_assoc _ V,on_grow]
  have r : corrected C (fun z => grow l (L z)) f g R (l.W*Y) = corrected C L f g R Y := by
    funext z
    simp only [corrected,k]
  rw [r] at b
  simpa only [prior,lost,grow_wrong,on_grow] using b

end MIPStar.GapFormal.HS.Fine
end

/-! Numerical prefix price for the eight-bit table hash. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
open Real HS.Fine
namespace Protocol

def debit : ℝ := 1163443/20000000

lemma root_charge : √(χ*δ) ≤ 0.00088803079 := by
  rw [sqrt_le_iff]; norm_num [χ,δ]

lemma reserve : 1 ≤ (1.03536356:ℝ)^2*margin 0.0298 (χ*δ) := by
  have a : √(χ*δ*((0.0298:ℝ)⁻¹^2+(0.0298:ℝ)⁻¹)) ≤ 0.030240447 := by
    rw [sqrt_le_iff]; norm_num [χ,δ]
  unfold margin
  linarith only [a,root_charge]

lemma debit_bound : prefixPrice δ χ 1.03536356 ≤ debit := by
  have a : √δ ≤ 0.013390155 := by rw [sqrt_le_iff]; norm_num [δ]
  have b : √(2:ℝ) ≤ 1.414213563 := by rw [sqrt_le_iff]; norm_num
  have c : √(2*(χ*δ)) ≤ 0.00125586518 := by
    rw [sqrt_le_iff]; norm_num [δ,χ]
  have d : √(δ+√(2*(χ*δ))) ≤ 0.037883525 :=
    (sqrt_le_sqrt (add_le_add_right c δ)).trans (by rw [sqrt_le_iff]; norm_num [δ])
  apply le_trans (b:=0.013390155*(1.414213563+0.00088803079*1.03536356)+
    1.03536356*0.037883525)
  · unfold prefixPrice
    have := root_charge
    gcongr
  · norm_num [debit]

end Protocol
end MIPStar.GapFormal.HalfGap.Wire
end

/-! The outgoing and incoming collision bounds imply a relative charge. -/
noncomputable section
namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
open HalfGap.Wire.Protocol (constants ρ)
variable {G F I : Type} [Fintype G] [DecidableEq F] [DecidableEq I]
  (s : P → F) (p : Z → F → I) (v : Z → P → I) (ok : G → Bool) (t : G → P)
  (K : Projectors G ι)
local notation "r₀" => HalfGap.Wire.Protocol.root
local notation "d₀" => HalfGap.Wire.Protocol.δ

def fields (z : Z) (i : P) := (p z (s i), v z i)

def entry (z : Z) (a : I × I) (u : G) := ok u && decide (p z (s (t u)) ≠ a.1)

def repair (z : Z) (a : I × I) (u : G) :=
  entry s p ok t z a u && decide (v z (t u) = a.2)

omit [Fintype P] [DecidableEq P] [DecidableEq F] in
lemma collide (he : Collision μ v r₀) :
    Collision μ (fields s p v) d₀ := by
  intro i j hij
  refine le_trans (μ.mono ?_) ((he i j hij).trans constants.2.1)
  intro z
  simp only [fields,Prod.mk.injEq]
  split
  · rename_i h
    rw [if_pos h.2]
  · split <;> norm_num

omit [Fintype P] [DecidableEq P] [Fintype G] in
lemma relative (hp : Collision μ p ρ) (he : Collision μ v r₀) (i : P) (u : G) :
    μ.E (fun z => if repair s p v ok t z (fields s p v z i) u then 1 else 0) ≤
      d₀*μ.E (fun z => if entry s p ok t z (fields s p v z i) u then 1 else 0) := by
  by_cases o : ok u = true
  · by_cases a : s (t u) = s i
    · simp [repair,entry,fields,a,Draw.const]
    have ne : t u ≠ i := fun h => a (congrArg s h)
    have b := hp _ _ a
    have e : μ.E (fun z => if p z (s (t u)) ≠ p z (s i) then 1 else 0) =
        1-μ.E (fun z => if p z (s (t u)) = p z (s i) then 1 else 0) := by
      have j := μ.sub (fun _ => 1)
        (fun z => if p z (s (t u)) = p z (s i) then 1 else 0)
      rw [μ.const] at j
      refine Eq.trans ?_ j
      congr 1
      funext z
      by_cases c : p z (s (t u)) = p z (s i) <;> simp [c]
    simp only [repair,entry,fields,o,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,e]
    refine (le_trans (μ.mono ?_) (he _ _ ne)).trans ?_
    · intro z
      split
      · rename_i k
        rw [if_pos k.2]
      · split <;> norm_num
    · rw [← constants.1,mul_comm]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left b _) (by norm_num [HalfGap.Wire.Protocol.δ])
  · simp [repair,entry,o,Draw.const]

theorem hit (hp : Collision μ p ρ) (he : Collision μ v r₀) :
    Hit μ (fields s p v) (fun z j => BridgeWalsh.select K (repair s p v ok t z j))
      (fun z j => BridgeWalsh.select K (entry s p ok t z j)) d₀ := by
  intro i τ _ Y
  simp only [resolve_selected,μ.sum,Finset.mul_sum]
  refine sum_le_sum fun u _ => ?_
  have h := mul_le_mul_of_nonneg_right (relative s p v ok t hp he i u) (sqF_nn (Y*K.E u))
  rw [mul_assoc,← μ.scale',← μ.scale'] at h
  simpa only [ite_mul,one_mul,zero_mul] using h
end MIPStar.GapFormal.HS.Fine
end

/-! Both changes of image and the prefix comparison at one stage. -/

noncomputable section

namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
open HalfGap.Wire.Protocol (debit)
local notation "d₀" => HalfGap.Wire.Protocol.δ

def sep : ℝ := 1.255002

lemma sep_pos : 0 < sep := by norm_num [sep]

def stageFee (T : ℝ) := √T+debit*√T+√(sep*d₀)

lemma stageFee_nn (T : ℝ) : 0 ≤ stageFee T := by
  unfold stageFee debit
  positivity

/-- Fixed previous challenges, averaging over the unrevealed data (eq:Efull). -/
theorem stage_cost {T x y b a c η : ℝ} (ht : 0 ≤ T)
    (h₁ : √b ≤ √c+√(T*x)) (h₂ : √c ≤ √d₀*√a+debit*√η)
    (h₃ : √a ≤ √y+√(sep*x)) (h₄ : η ≤ T*x) :
    √b ≤ stageFee T*√x+√d₀*√y := by
  have e := h₂.trans (add_le_add (mul_le_mul_of_nonneg_left h₃ (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₄) (by norm_num [debit] : 0 ≤ debit)))
  have hh := h₁.trans (add_le_add_left e _)
  rw [sqrt_mul ht,sqrt_mul sep_pos.le] at hh
  rw [stageFee,sqrt_mul sep_pos.le]
  linarith only [hh]

/-- The pointwise charges supplied by a physical prefix comparison (eq:Efull). -/
structure Pass (D : Projectors A κ) (C : Projectors A ι)
    (Y V : Matrix κ ι ℂ) (T x : ℝ) : Prop where
  forward : ∃ Q : Op κ, Orth Q ∧ (∀ a, D.E a*Q = Q*D.E a) ∧
    sqF (V-aligned D C (Q*Y)) ≤ T*x
  loss : wrong D C Y ≤ T*x
  shift : sqF (V-Y) ≤ sep*x
variable (μ : Draw Z) {D : Z → Projectors A κ} {C : Z → Projectors A ι}
  {Y : Matrix κ ι ℂ} {V : Z → Matrix κ ι ℂ} {T : ℝ} {x : Z → ℝ}
  (h : ∀ z, Pass (D z) (C z) Y (V z) T (x z))
include h

omit [DecidableEq A] in
/-- Transfer a frame measurement to the aligned matrix with its first displacement cost
(eq:Efull). -/
theorem Pass.front {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a)) :
    √(μ.E fun z => frame (D z) (V z) (R z)) ≤
    √(μ.E fun z => ∑ a, sqF ((D z).E a*Y*(C z).E a*R z a))+√(T*μ.E x) := by
  rw [← μ.scale]
  refine μ.lift_add ?_ (fun z => sum_nonneg fun a _ => sqF_nn _)
    (fun z => (wrong_nn _ _ _).trans (h z).loss)
  intro z
  obtain ⟨Q,hq,hc,he⟩ := (h z).forward
  exact (forward_frame (D z) (C z) Y (hr z) (V z) hq hc).trans
    (add_le_add_right (sqrt_le_sqrt he) _)

omit [DecidableEq A] in
/-- Return to the incoming readout using the separation allowance (eq:Efull). -/
theorem Pass.back {U : Z → A → Op ι} (hu : ∀ z a, Orth (U z a)) :
    √(prior Y D μ U) ≤
    √(μ.E fun z => frame (D z) (V z) (U z))+√(sep*μ.E x) := by
  rw [← μ.scale]
  refine μ.lift_add ?_ (fun z => frame_nn _ _ _) (fun z => (sqF_nn _).trans (h z).shift)
  intro z
  exact (frame_lip (D z) Y (hu z) (V z)).trans
    (add_le_add_right (sqrt_le_sqrt (h z).shift) _)

/-- Combine both changes with the packed root estimate for a single stage (eq:Efull). -/
theorem Pass.cost {R U : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (hu : ∀ z a, Orth (U z a)) (ht : 0 ≤ T)
    (he : √(μ.E fun z => ∑ a, sqF ((D z).E a*Y*(C z).E a*R z a)) ≤
      √d₀*√(prior Y D μ U)+debit*√(μ.E fun z => wrong (D z) (C z) Y)) :
    √(μ.E fun z => frame (D z) (V z) (R z)) ≤
      stageFee T*√(μ.E x)+√d₀*√(μ.E fun z => frame (D z) (V z) (U z)) := by
  refine stage_cost ht (Pass.front μ h hr) he (Pass.back μ h hu) ?_
  rw [← μ.scale]
  exact μ.mono fun z => (h z).loss
end MIPStar.GapFormal.HS.Fine
end

/-! Conditional root estimate on the actual full-prompt vector. -/

noncomputable section

namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
open HalfGap.Wire.Protocol (debit reserve debit_bound ρ)
variable {G F I L : Type} [Fintype G] [Fintype I] [DecidableEq I]
  [Fintype L] [Nonempty P] [Nonempty I] [Nonempty B]
  (s : P → F) (p : Z → F → I) (v : Z → P → I) (ok : G → Bool) (t : G → P)
  (K : Projectors G ι) (D : Z × H → Projectors L κ)
  (a : Z × H → L → (I × I) × B) (V : Z × H → Matrix κ ι ℂ)
local notation "r₀" => HalfGap.Wire.Protocol.root
local notation "d₀" => HalfGap.Wire.Protocol.δ
local notation "c₀" => HalfGap.Wire.Protocol.χ

theorem estimate (Y : Matrix κ ι ℂ) {T : ℝ} (ht : 0 ≤ T)
    (x : Z × H → ℝ) (hp : Collision μ p ρ) (hf : Collision μ v r₀)
    (hg : Collision ν g c₀)
    (h : ∀ z, Pass (coarse (D z) (a z)) (coarse C (jointLabel (fields s p v) g z))
      Y (V z) T (x z)) :
    √((μ.product ν).E fun z => mass (D z) K (V z)
      (fixes ok (fun l => (a z l).1.1) (fun l => (a z l).1.2)
        (fun w => p z.1 (s (t w))) (fun w => v z.1 (t w)))) ≤
    stageFee T*√((μ.product ν).E x)+
    √d₀*√((μ.product ν).E fun z => mass (D z) K (V z)
      (fails ok (fun l => (a z l).1.1) (fun w => p z.1 (s (t w))))) := by
  let R := liftTest H B (fun z j => BridgeWalsh.select K (repair s p v ok t z j))
  let U := liftTest H B (fun z j => BridgeWalsh.select K (entry s p ok t z j))
  let D' := fun z => coarse (D z) (a z)
  have e := (hit s p v ok t K hp hf).packed C D' Y (collide s p v hf) hg
    (by norm_num [HalfGap.Wire.Protocol.δ]) (by norm_num [HalfGap.Wire.Protocol.χ])
    (fun _ _ => choose_orth _ _) (fun _ _ => choose_orth _ _)
    (by norm_num) (by norm_num) (by norm_num) reserve
  have u := e.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right debit_bound (sqrt_nonneg _)) _)
  have b := Pass.cost (μ.product ν) h (R:=R) (U:=U)
    (fun _ _ => choose_orth _ _) (fun _ _ => choose_orth _ _) ht u
  have hr (z) : frame (D' z) (V z) (R z) = mass (D z) K (V z)
      (fixes ok (fun l => (a z l).1.1) (fun l => (a z l).1.2)
        (fun w => p z.1 (s (t w))) (fun w => v z.1 (t w))) :=
    frame_event (D z) K (V z) (a z) (fun j => repair s p v ok t z.1 j.1)
  have hu (z) : frame (D' z) (V z) (U z) = mass (D z) K (V z)
      (fails ok (fun l => (a z l).1.1) (fun w => p z.1 (s (t w)))) :=
    frame_event (D z) K (V z) (a z) (fun j => entry s p ok t z.1 j.1)
  unfold D' at hr hu
  simpa only [hr,hu] using b

end MIPStar.GapFormal.HS.Fine
end

/-! Reverse-stage feedback for the full transcript. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS HS.Fine Matrix Finset Real
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {Z ι κ : Type} [Fintype Z] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
local notation "d₀" => Wire.Protocol.δ

/-- The full transcript is compared to one opposite decoder outcome at all boundaries. -/
structure Route where
  bad : Fin 17 → ℝ
  turn : Fin 16 → ℝ
  bad_nn : ∀ i, 0 ≤ bad i
  turn_nn : ∀ j, 0 ≤ turn j
  step : ∀ j : Fin 16, bad j.castSucc ≤ bad j.succ + turn j

namespace Route

def measured {L G F : Type} [Fintype L] [Fintype G] [DecidableEq F]
    (ok : G → Bool) (w : Fin 17 → L → F) (y : Fin 17 → G → F)
    (D : Projectors L κ) (K : Projectors G ι) (V : Matrix κ ι ℂ) : Route where
  bad i := mass D K V (fails ok (w i) (y i))
  turn j := mass D K V (fixes ok (w j.castSucc) (w j.succ) (y j.castSucc) (y j.succ))
  bad_nn _ := mass_nn _ _ _ _
  turn_nn _ := mass_nn _ _ _ _
  step j := by
    unfold HS.mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    have := sqF_nn (D.E l*V*K.E u)
    by_cases h : y j.succ u = w j.succ l
    · simp [fixes,fails,h]
    · by_cases g : ok u = true
      · simp [fixes,fails,h,g]
        split <;> first | assumption | exact le_rfl
      · simp [fixes,fails,g]

def mean (p : Draw Z) (r : Z → Route) : Route where
  bad i := p.E fun z => (r z).bad i
  turn j := p.E fun z => (r z).turn j
  bad_nn _ := p.nn fun z => (r z).bad_nn _
  turn_nn _ := p.nn fun z => (r z).turn_nn _
  step j := by
    have h := p.mono fun z => (r z).step j
    rwa [p.add] at h

def Bound (T x : ℝ) (j : Fin 16) (r : Route) : Prop :=
  √(r.turn j) ≤ stageFee T*√x+√d₀*√(r.bad j.castSucc)
variable {b : ℝ} {w : Fin 17 → ℝ}

/-- A reverse payment table takes one step from j+1 to j. -/
structure Table (b : ℝ) (w : Fin 17 → ℝ) : Prop where
  pos : 0 < b
  nn : ∀ i, 0 ≤ w i
  small : ∀ j : Fin 16, b*w j.succ < 1
  cost : ∀ j : Fin 16, w j.succ*d₀ ≤ (w j.succ-w j.castSucc)*(1-b*w j.succ)

lemma one (p : Table b w) (r : Route) (j : Fin 16) {T x : ℝ}
    (hx : 0 ≤ x) (h : r.Bound T x j) :
    w j.castSucc*r.bad j.castSucc ≤ w j.succ*r.bad j.succ + (stageFee T)^2*x/b := by
  have ht := r.turn_nn j
  have hu := r.bad_nn j.succ
  have hw := r.step j
  have cost := p.cost j
  rw [← sq_sqrt (show 0 ≤ d₀ by norm_num [Wire.Protocol.δ])] at cost
  have e := Connes.Dinur.HalfGap.save (r:=√(r.bad j.succ+r.turn j))
    (u:=√(r.bad j.succ)) (e:=√(r.turn j)) p.pos (p.nn _) (p.small j) cost
    (by rw [sq_sqrt hu,sq_sqrt ht,sq_sqrt (add_nonneg hu ht)])
    (sqrt_nonneg _) (le_trans h (add_le_add_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hw) (sqrt_nonneg d₀)) _))
  rw [sq_sqrt (add_nonneg hu ht),sq_sqrt hu,mul_pow,sq_sqrt hx] at e
  exact (mul_le_mul_of_nonneg_left hw (p.nn _)).trans e

theorem bill (p : Table b w) (r : Route) {T : ℝ} {x : Fin 16 → ℝ}
    (hx : ∀ j, 0 ≤ x j) (h : ∀ j, r.Bound T (x j) j) :
    w 0*r.bad 0 ≤ w (Fin.last 16)*r.bad (Fin.last 16) +
      (16*(stageFee T)^2)*(Draw.uniform (Fin 16)).E x/b := by
  have e := sum_le_sum (s:=univ) fun j _ => one p r j (hx j) (h j)
  rw [sum_add_distrib,← sum_div,← Finset.mul_sum] at e
  have k := (Fin.sum_univ_castSucc (fun i => w i*r.bad i)).symm.trans
    (Fin.sum_univ_succ (fun i => w i*r.bad i))
  have a : 16*(Draw.uniform (Fin 16)).E x = ∑ j, x j := by
    rw [Draw.E,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Draw.uniform,Fintype.card_fin,Nat.cast_ofNat]
    ring
  rw [mul_comm 16,mul_assoc,a]
  linarith only [e,k]

end Route
end MIPStar.GapFormal.HalfGap
end
