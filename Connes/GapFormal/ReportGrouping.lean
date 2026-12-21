import Connes.GapFormal.AlignCut

/-! Dinur/paper/costdirect.tex eq:Efull. Charge the two changes
of state and apply the uniform-stage coefficient. -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice
open Signal Real
set_option maxHeartbeats 1000000

namespace W
/-- Combined cost of one prefix change including packing and root errors. -/
def stageFee (T : ℝ) := √T+packed*√T+√(1256/1000*rootError)

/-- The packed displacement price is nonnegative. -/
lemma packed_nn : 0 ≤ packed := by unfold packed off; positivity
/-- The stage coefficient is nonnegative. -/
lemma stageFee_nn (T : ℝ) : 0 ≤ stageFee T := by
  have := packed_nn
  unfold stageFee
  positivity

/-- Fixed previous challenges, averaging over the unrevealed data. -/
theorem stage_cost {T x y b a c η : ℝ} (ht : 0 ≤ T)
    (h₁ : √b ≤ √c+√(T*x)) (h₂ : √c ≤ √rootError*√a+packed*√η)
    (h₃ : √a ≤ √y+√(1256/1000*x)) (h₄ : η ≤ T*x) :
    √b ≤ stageFee T*√x+√rootError*√y := by
  have e := h₂.trans (add_le_add (mul_le_mul_of_nonneg_left h₃ (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₄) packed_nn))
  have hh := h₁.trans (add_le_add_left e _)
  rw [sqrt_mul ht,sqrt_mul (by norm_num : (0:ℝ) ≤ 1256/1000)] at hh
  rw [stageFee,sqrt_mul (by norm_num : (0:ℝ) ≤ 1256/1000)]
  linarith only [hh]
end W

variable {Z : Type} [Fintype Z] (μ : Draw Z) {x y b : Z → ℝ} {c d : ℝ}

/-- Lift a two-price root estimate to the averaged losses. -/
theorem two_prices (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z)
    (h : ∀ z, √(b z) ≤ c*√(x z)+d*√(y z)) :
    √(μ.E b) ≤ c*√(μ.E x)+d*√(μ.E y) := by
  have e := μ.lift_add (f:=b) (u:=fun z => c^2*x z) (v:=fun z => d^2*y z)
    (by simpa only [sqrt_mul (sq_nonneg _),sqrt_sq hc,sqrt_sq hd] using h)
    (fun z => mul_nonneg (sq_nonneg _) (hx z)) (fun z => mul_nonneg (sq_nonneg _) (hy z))
  rwa [μ.scale,μ.scale,sqrt_mul (sq_nonneg _),sqrt_mul (sq_nonneg _),sqrt_sq hc,sqrt_sq hd] at e

/-- The law includes stage, type, orientation and the visible prefix. Different stages need only
have the same full marginal. -/
theorem Tuning.stage_mean {t : Tariff} {f : Fees t} (g : Tuning f)
    {R : ℝ} (hr : 0 ≤ R)
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z) (hi : μ.E y ≤ R^2)
    (h : ∀ z, √(b z) ≤ W.stageFee f.TK*√(x z)+√W.rootError*√(y z)) :
    √(18*μ.E b) ≤ √(t.TC*μ.E x)+W.feedback*R := by
  have e := two_prices μ (W.stageFee_nn _) (sqrt_nonneg _) hx hy h
  have eh := sqrt_le_sqrt hi
  rw [sqrt_sq hr] at eh
  have ht := (f.short.funds.pos.trans f.short.funds.cost).le
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 18)]
  refine le_trans ?_ (g.corrections hr)
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [sqrt_mul ht,sqrt_mul (by norm_num [W.rootError] : 0 ≤ 1256/1000*W.rootError)]
  unfold W.stageFee at e
  linarith only [e,mul_le_mul_of_nonneg_left eh (sqrt_nonneg W.rootError)]

end MIPStar.GapFormal.ScalePrice

/-! Pointwise information budget and
its transfer to a stage, conditioned on everything visible in the prefix. -/
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

section
open Real ScalePrice

variable {A Z : Type} [Fintype A] [Fintype Z] [DecidableEq ι] [DecidableEq κ]

/-- The pointwise charges supplied by a physical prefix comparison. -/
structure HandOff (D : Projectors A κ) (C : Projectors A ι)
    (Y V : Matrix κ ι ℂ) (T x : ℝ) : Prop where
  forward : ∃ Q : Op κ, Orth Q ∧ (∀ a, D.E a*Q = Q*D.E a) ∧
    sqF (V-aligned D C (Q*Y)) ≤ T*x
  loss : wrong D C Y ≤ T*x
  shift : sqF (V-Y) ≤ 1256/1000*x

omit [DecidableEq ι] in
/-- Frame energy is a sum of nonnegative terms. -/
lemma frame_nn (D : Projectors A κ) (Y : Matrix κ ι ℂ) (R : A → Op ι) :
    0 ≤ frame D Y R := sum_nonneg fun _ _ => sqF_nn _

variable (μ : Draw Z) {D : Z → Projectors A κ} {C : Z → Projectors A ι}
  {Y : Matrix κ ι ℂ} {V : Z → Matrix κ ι ℂ} {T : ℝ} {x : Z → ℝ}
  (h : ∀ z, HandOff (D z) (C z) Y (V z) T (x z))
include h

/-- Transfer a frame measurement to the aligned matrix with its first displacement cost. -/
theorem HandOff.front {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a)) :
    √(μ.E fun z => frame (D z) (V z) (R z)) ≤
    √(μ.E fun z => ∑ a, sqF ((D z).E a*Y*(C z).E a*R z a))+√(T*μ.E x) := by
  rw [← μ.scale]
  refine μ.lift_add ?_ (fun z => sum_nonneg fun a _ => sqF_nn _)
    (fun z => (wrong_nn _ _ _).trans (h z).loss)
  intro z
  obtain ⟨Q,hq,hc,he⟩ := (h z).forward
  exact (forward_frame (D z) (C z) Y (hr z) (V z) hq hc).trans
    (add_le_add_right (sqrt_le_sqrt he) _)

/-- Return to the incoming readout using the separation allowance. -/
theorem HandOff.back {U : Z → A → Op ι} (hu : ∀ z a, Orth (U z a)) :
    √(prior Y D μ U) ≤
    √(μ.E fun z => frame (D z) (V z) (U z))+√(1256/1000*μ.E x) := by
  rw [← μ.scale]
  refine μ.lift_add ?_ (fun z => frame_nn _ _ _) (fun z => (sqF_nn _).trans (h z).shift)
  intro z
  exact (frame_lip (D z) Y (hu z) (V z)).trans
    (add_le_add_right (sqrt_le_sqrt (h z).shift) _)

/-- Combine both changes with the packed root estimate for a single stage. -/
theorem HandOff.cost {R U : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (hu : ∀ z a, Orth (U z a)) (ht : 0 ≤ T)
    (he : √(μ.E fun z => ∑ a, sqF ((D z).E a*Y*(C z).E a*R z a)) ≤
      √W.rootError*√(prior Y D μ U)+W.packed*√(μ.E fun z => wrong (D z) (C z) Y)) :
    √(μ.E fun z => frame (D z) (V z) (R z)) ≤
      W.stageFee T*√(μ.E x)+√W.rootError*√(μ.E fun z => frame (D z) (V z) (U z)) := by
  refine W.stage_cost ht (HandOff.front μ h hr) he (HandOff.back μ h hu) ?_
  rw [← μ.scale]
  exact μ.mono fun z => (h z).loss

end

/-! Resolve the actual joint law
of the successful decoder and full transcript on the full vector. -/
section
variable {L G A : Type} [Fintype L] [Fintype G] [Fintype A]
  [DecidableEq ι] [DecidableEq κ]
  (D : Projectors L κ) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Joint mass of a predicate at the full prompt. -/
def mass (b : L → G → Bool) :=
  ∑ l, ∑ w, if b l w then sqF (D.E l*Y*K.E w) else 0

/-- Each joint decoder and transcript event has nonnegative mass. -/
theorem mass_nn (b : L → G → Bool) : 0 ≤ mass D K Y b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split
    · exact sqF_nn _
    · exact le_rfl

/-- Increasing an event increases its measured mass. -/
lemma mass_le {b c : L → G → Bool} (h : ∀ l w, b l w → c l w) :
    mass D K Y b ≤ mass D K Y c := by
  refine sum_le_sum fun l _ => sum_le_sum fun w _ => ?_
  split
  · rename_i hb
    rw [if_pos (h l w hb)]
  · split
    · exact sqF_nn _
    · exact le_rfl

/-- Coarse transcript readout computes the fine joint event mass. -/
theorem frame_event [DecidableEq A] (a : L → A) (b : A → G → Bool) :
    frame (coarse D a) Y (fun j => BridgeWalsh.select K (b j)) =
    mass D K Y (fun l => b (a l)) := by
  unfold frame
  simp only [Matrix.mul_assoc]
  rw [group_array D a (fun j => Y*BridgeWalsh.select K (b j))]
  simp only [← Matrix.mul_assoc,resolve_selected,mass]

/-- Thinking of a correction as a Boolean edge on a string of discrepancies avoids imposing any
independence across stages. -/
def fails {F : Type} [DecidableEq F] (ok : G → Bool) (w : L → F) (y : G → F)
    (l : L) (u : G) := ok u && decide (y u ≠ w l)

/-- A successful decoder disagrees with the incoming claim and agrees with the next claim. -/
def fixes {F : Type} [DecidableEq F] (ok : G → Bool) (w w' : L → F)
    (y y' : G → F) (l : L) (u : G) := fails ok w y l u && decide (y' u = w' l)

end

/-! Dinur/paper/costdirect.tex, full transcript on the same vector.
Taking all wrong-to-correct transitions in the upper bound suffices
because the proof never changes that vector simultaneously at all stages (sec:direct). -/
section
variable {L G F : Type} {n : ℕ} [DecidableEq F] (ok : G → Bool)
  (w : Fin (n+1) → L → F) (y : Fin (n+1) → G → F)

/-- Correction of a wrong incoming claim at a particular stage. -/
def correction (j : Fin n) := fixes ok (w j.castSucc) (w j.succ) (y j.castSucc) (y j.succ)

/-- Every incorrect claim either remains wrong at the end or is followed by a correction. -/
lemma covers (l : L) (u : G) (i : Fin (n+1)) (h : fails ok (w i) (y i) l u) :
    fails ok (w (Fin.last n)) (y (Fin.last n)) l u ∨ ∃ j, correction ok w y j l u := by
  induction i using Fin.reverseInduction with
  | last => exact Or.inl h
  | cast i ih =>
    by_cases e : y i.succ u = w i.succ l
    · exact Or.inr ⟨i,by simp only [correction,fixes,h,e,decide_true,Bool.and_self]⟩
    · exact ih (by simp [fails,e,(Bool.and_eq_true _ _ |>.mp h).1])

/-- Bound the weighted error indicator by the last error and all correction indicators. -/
lemma cover_weight (l : L) (u : G) (i : Fin (n+1)) {m : ℝ} (hm : 0 ≤ m) :
    (if fails ok (w i) (y i) l u then m else 0) ≤
      (if fails ok (w (Fin.last n)) (y (Fin.last n)) l u then m else 0)+
      ∑ j, if correction ok w y j l u then m else 0 := by
  have nn (a : Bool) : 0 ≤ if a then m else 0 := by split <;> first | exact hm | exact le_rfl
  have hp := sum_nonneg (s:=univ) fun j _ => nn (correction ok w y j l u)
  split
  · rename_i h
    rcases covers ok w y l u i h with he | ⟨j,hj⟩
    · rw [if_pos he]
      exact le_add_of_nonneg_right hp
    · have hs := single_le_sum (f:=fun j => if correction ok w y j l u then m else 0)
        (fun k _ => nn _) (mem_univ j)
      simp only [if_pos hj] at hs
      exact hs.trans (le_add_of_nonneg_left (nn _))
  · exact add_nonneg (nn _) hp

variable [Fintype L] [Fintype G] [DecidableEq ι] [DecidableEq κ]
  (D : Projectors L κ) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Cover every incorrect claim on success, even when the vector depends on the full challenge
and the hash. -/
theorem cover (i : Fin (n+1)) :
    mass D K Y (fails ok (w i) (y i)) ≤
      mass D K Y (fails ok (w (Fin.last n)) (y (Fin.last n)))+
        ∑ j, mass D K Y (correction ok w y j) := by
  unfold mass
  rw [sum_comm (f:=fun j l => ∑ u,
    if correction ok w y j l u then sqF (D.E l*Y*K.E u) else 0),← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [sum_comm (f:=fun j u => if correction ok w y j l u then
    sqF (D.E l*Y*K.E u) else 0),← sum_add_distrib]
  exact sum_le_sum fun u _ => cover_weight ok w y l u i (sqF_nn _)

end

/-! A conditional stage with
the original decoder and ungrouped full outputs. -/
open Real ScalePrice

variable {P F Z H B G L : Type} [Fintype P] [DecidableEq P] [Fintype F]
  [DecidableEq F] [Fintype Z] [Fintype H] [Fintype B] [DecidableEq B]
  [Fintype G] [Fintype L] [DecidableEq ι] [DecidableEq κ]
  (s : P → F) (v : Z → P → F) (ok : G → Bool) (t : G → P)
  (K : Projectors G ι) (C : Projectors P ι) (D : Z × H → Projectors L κ)
  {μ : Draw Z} {ν : Draw H} {g : H → P → B}
  (a : Z × H → L → (F × F) × B) (V : Z × H → Matrix κ ι ℂ)

/-- After fixing the prefix, transfer the measured comparison cost to the event of an actual
correction on the full vector (eq:Efull). -/
theorem Collision.prefix_estimate (Y : Matrix κ ι ℂ) {T : ℝ} (ht : 0 ≤ T)
    (x : Z × H → ℝ) (hf : Collision μ v W.rootError) (hg : Collision ν g W.collision)
    (h : ∀ z, HandOff (coarse (D z) (a z)) (coarse C (jointLabel (HS.fields s v) g z))
      Y (V z) T (x z)) :
    √((μ.product ν).E fun z => mass (D z) K (V z)
      (fixes ok (fun l => (a z l).1.1) (fun l => (a z l).1.2)
        (fun w => s (t w)) (fun w => v z.1 (t w)))) ≤
    W.stageFee T*√((μ.product ν).E x)+
    √W.rootError*√((μ.product ν).E fun z => mass (D z) K (V z)
      (fails ok (fun l => (a z l).1.1) (fun w => s (t w)))) := by
  let R := fun (z : Z × H) (j : (F × F) × B) => repair s v ok t K z.1 j.1
  let U := fun (_ : Z × H) => early (B:=B) s ok t K
  let D' := fun z => coarse (D z) (a z)
  have he := hf.claims s v ok t K C D' Y hg
  have hc := HandOff.cost (μ.product ν) h (R:=R) (U:=U)
    (fun _ _ => choose_orth _ _) (fun _ _ => choose_orth _ _) ht he
  have hr (z) : frame (D' z) (V z) (R z) = mass (D z) K (V z)
      (fixes ok (fun l => (a z l).1.1) (fun l => (a z l).1.2)
        (fun w => s (t w)) (fun w => v z.1 (t w))) :=
    frame_event (D z) K (V z) (a z)
      (fun j => returned s v ok t z.1 j.1)
  have hu (z) : frame (D' z) (V z) (U z) = mass (D z) K (V z)
      (fails ok (fun l => (a z l).1.1) (fun w => s (t w))) :=
    frame_event (D z) K (V z) (a z) (fun j => incoming s ok t j.1.1)
  unfold D' at hr hu
  simpa only [hr,hu] using hc

end MIPStar.GapFormal.HS

/-! Average the full transcript
over any mixture of prompts, with one uniform hidden inspection. -/
namespace MIPStar.GapFormal.ScalePrice
open Signal Real Finset
set_option maxHeartbeats 900000

/-- Unnormalized event probabilities at the same full prompt. -/
structure PathMass (n : ℕ) where
  bad : Fin (n+1) → ℝ
  edge : Fin n → ℝ
  bad_nn : ∀ j, 0 ≤ bad j
  edge_nn : ∀ j, 0 ≤ edge j
  cover : ∀ i, bad i ≤ bad (Fin.last n)+∑ j, edge j

namespace PathMass
variable {n : ℕ} {Z : Type} [Fintype Z]

/-- Claim and correction masses measured on the actual joint matrix. -/
def measured {L G F ι κ : Type} [Fintype L] [Fintype G] [DecidableEq F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ok : G → Bool) (w : Fin (n+1) → L → F) (y : Fin (n+1) → G → F)
    (D : Connes.Dinur.Bridge.Projectors L κ) (K : Connes.Dinur.Bridge.Projectors G ι)
    (Y : Matrix κ ι ℂ) : PathMass n where
  bad i := HS.mass D K Y (HS.fails ok (w i) (y i))
  edge j := HS.mass D K Y (HS.correction ok w y j)
  bad_nn _ := HS.mass_nn _ _ _ _
  edge_nn _ := HS.mass_nn _ _ _ _
  cover := HS.cover ok w y D K Y

/-- Average path masses over the prompt draw while preserving the covering inequality. -/
def average (p : Draw Z) (u : Z → PathMass n) : PathMass n where
  bad i := p.E fun z => (u z).bad i
  edge j := p.E fun z => (u z).edge j
  bad_nn _ := p.nn fun z => (u z).bad_nn _
  edge_nn _ := p.nn fun z => (u z).edge_nn _
  cover i := by
    have h := p.mono fun z => (u z).cover i
    rwa [p.add,p.sum] at h

variable (d : PathMass 18)

/-- Probability mass of the final incorrect claim. -/
def finalMass := d.bad (Fin.last 18)
/-- Total mass of corrections along the transcript. -/
def edges := ∑ j, d.edge j
/-- Root bound covering the error at every claim. -/
def radius := √(d.finalMass+d.edges)
/-- Average incoming error at a uniformly sampled stage. -/
def inCost := (Draw.uniform (Fin 18)).E fun j => d.bad j.castSucc
/-- Average correction mass at a uniformly sampled stage. -/
def turnCost := (Draw.uniform (Fin 18)).E d.edge

/-- Total correction mass is nonnegative. -/
lemma edges_nn : 0 ≤ d.edges := sum_nonneg fun _ _ => d.edge_nn _
/-- Final error mass is nonnegative. -/
lemma last_nn : 0 ≤ d.finalMass := d.bad_nn _

/-- Eighteen times the uniform correction cost counts all edges. -/
lemma turns : 18*d.turnCost=d.edges := by
  rw [turnCost,Draw.E,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Draw.uniform,Fintype.card_fin,Nat.cast_ofNat]
  ring

/-- The square of the radius bounds any one claim's error. -/
theorem covered (i : Fin 19) : d.bad i ≤ d.radius^2 := by
  rw [radius,sq_sqrt (add_nonneg d.last_nn d.edges_nn)]
  exact d.cover i

/-- The same squared radius bounds the average incoming error. -/
theorem incoming : d.inCost ≤ d.radius^2 := by
  have h := (Draw.uniform (Fin 18)).mono fun j => d.covered j.castSucc
  rwa [Draw.const] at h

variable {t : Tariff} {f : Fees t} (g : Tuning f) (e : Ledger)

include g in
/-- Margin at each prior claim and the two exact requirements for the final tariff. The
conditional stage estimate is `Collision.prefix_estimate`. -/
theorem transcript (p : Draw Z) (x y b : Z → ℝ)
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z)
    (he : p.E x = e.C) (hi : p.E y = d.inCost) (hb : p.E b = d.turnCost)
    (hl : d.finalMass ≤ (e.last t)^2)
    (h : ∀ z, √(b z) ≤ W.stageFee f.TK*√(x z)+√W.rootError*√(y z)) :
    e.Transcript t d.radius (√d.edges) := by
  refine ⟨sqrt_nonneg _,sqrt_nonneg _,?_,?_⟩
  · rw [radius,sq_sqrt (add_nonneg d.last_nn d.edges_nn),sq_sqrt d.edges_nn]
    exact add_le_add_left hl _
  · have h₁ := g.stage_mean p (show 0 ≤ d.radius from sqrt_nonneg _) hx hy
      (hi.trans_le d.incoming) h
    rwa [he,hb,d.turns] at h₁

end PathMass

end MIPStar.GapFormal.ScalePrice

/-! The three changes required
by the packed prefix estimate, for either placement of the full prompt. -/
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

section
open Real ScalePrice ScalePrice.Stack
local notation "N₂" => BridgeJoin.sq

variable {X Y A B L : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [Fintype A] [Fintype B] [Fintype L] [DecidableEq L] [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} {t : ScalePrice.Tariff} (b : Fees t)
  (S : Exposure G b.price ι κ) (x : X) (y : Y) (f : A → L) (g : B → L)
  (sep : Signal.Separate S) (h : ∀ u v, G.V x y u v = true → f u = g v)

/-- Weighted local loss plus the entropy charge for one pair. -/
def stageBill := t.k*Signal.loss S x y+S.D x y

/-- The stage charge is nonnegative. -/
lemma bill_nn : 0 ≤ stageBill b S x y :=
  add_nonneg (mul_nonneg t.pos.1.le (event_nn _ _ _ _)) (S.nonneg x y)

include sep h

/-- Derive all three transfer estimates with the full prompt on the left. -/
theorem full_left :
    HandOff (coarse (S.P x).toProjectors f) (flipped (coarse (S.Q y).toProjectors g))
      (rect (S.v y)) (rect (S.u x)) b.TK (stageBill b S x y) := by
  obtain ⟨_,hf,_,he⟩ := prefix_change b S x y f g sep h
  refine ⟨⟨(S.P x).cut,⟨(S.P x).hermitian,(S.P x).twice⟩,commute_cut _ _,?_⟩,?_,?_⟩
  · rw [← left_only (S.P x) (S.Q y) (S.fix_v y),← apply_left,← matched,
      ← rect_sub,rect_sq]
    exact hf
  · rw [matched_wrong]
    exact he
  · rw [← rect_sub,rect_sq]
    exact (S.separation b.sep x y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg t.pos.1.le (event_nn _ _ _ _))) (by norm_num))

/-- Derive the same estimates with the full prompt on the right. -/
theorem full_right :
    HandOff (coarse (S.Q y).toProjectors g) (flipped (coarse (S.P x).toProjectors f))
      (rect (S.u x))ᵀ (rect (S.v y))ᵀ b.TK (stageBill b S x y) := by
  obtain ⟨hf,_,he,_⟩ := prefix_change b S x y f g sep h
  refine ⟨⟨(S.Q y).cut,⟨(S.Q y).hermitian,(S.Q y).twice⟩,commute_cut _ _,?_⟩,?_,?_⟩
  · rw [← right_only (S.P x) (S.Q y) (S.fix_u x),← apply_right,← matched,
      ← Matrix.transpose_sub,transpose_sq,← rect_sub,rect_sq]
    exact hf
  · rw [matched_wrong']
    exact he
  · rw [← Matrix.transpose_sub,transpose_sq,diff,dot_sym,add_comm (sqF (rect (S.v y))),
      ← diff,← rect_sub,rect_sq]
    exact (S.separation b.sep x y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg t.pos.1.le (event_nn _ _ _ _))) (by norm_num))

end

/-! Dinur/paper/costpacked.tex. Forget the unused answer fields
before applying the comparison of measured reports. -/
variable {A P F : Type} [Fintype A] [Fintype P] [Fintype F] [DecidableEq P]
  [DecidableEq F] [DecidableEq ι] (C : Projectors A ι) (s : A → P) (v : P → F)

/-- Grouping outcomes twice equals grouping by the composite label (sec:packed). -/
theorem grouped : coarse (coarse C s) v = coarse C (fun x => v (s x)) := by
  have e : (coarse (coarse C s) v).E = (coarse C (fun x => v (s x))).E := by
    funext i
    apply BridgeWalsh.proj_ext C
    intro a
    rw [show (coarse (coarse C s) v).E i*C.E a =
      (coarse (coarse C s) v).E i*((coarse C s).E (s a)*C.E a) by
        rw [coarse_fine,if_pos rfl],← Matrix.mul_assoc,coarse_fine,coarse_fine]
    split <;> simp only [coarse_fine,if_true,Matrix.zero_mul]
  generalize coarse (coarse C s) v = X at *
  generalize coarse C (fun x => v (s x)) = Y at *
  cases X
  cases Y
  simp only [Projectors.mk.injEq]
  exact e

/-- The same grouping identity holds after transposing the effects (sec:packed). -/
theorem report_eq :
    coarse (flipped (coarse C s)) v = flipped (coarse C (fun x => v (s x))) := by
  rw [← flipped_coarse,grouped]

end MIPStar.GapFormal.HS
