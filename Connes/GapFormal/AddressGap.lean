import Connes.GapFormal.MatrixEvent

/-! Dinur/paper/costreuse.tex. Failure projections for successful
decoder readouts on either side (sec:reuse). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Decoder

section
variable {F A B X Y ι κ Z : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (P : Projectors A ι) (Q : Projectors B κ)
  (s : A → Bool) (t : B → Bool) (u : ι × κ → ℂ)

section

/-- Select all unsuccessful outcomes of a local measurement. -/
def failure := BridgeWalsh.select P (fun a => !(s a))
/-- Place the failure event on the left tensor factor. -/
def failL := failure P s ⊗ₖ (1 : Op κ)
/-- Place the failure event on the right tensor factor. -/
def failR := (1 : Op ι) ⊗ₖ failure Q t

/-- Left failure is an orthogonal projection. -/
lemma left_orth : Orth (failL (κ:=κ) P s) :=
  Orth.tensor (HS.choose_orth _ _) Orth.identity

/-- Right failure is an orthogonal projection. -/
lemma right_orth : Orth (failR (ι:=ι) Q t) :=
  Orth.identity.tensor (HS.choose_orth _ _)

/-- The left failure energy is its marginal event mass. -/
theorem left_event :
    N₂ (failL P s *ᵥ u) = event u P Q (fun a _ => !(s a)) := by
  rw [(left_orth P s).energy]
  change pair u (failure P s) 1 = _
  rw [← Q.sum,failure,BridgeWalsh.select,pair_sum_l,event]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_sum_r]
  refine sum_congr rfl fun j _ => ?_
  split
  · rfl
  · simp [pair]

/-- The right failure energy is its marginal event mass. -/
theorem right_event :
    N₂ (failR Q t *ᵥ u) = event u P Q (fun _ b => !(t b)) := by
  rw [(right_orth Q t).energy]
  change pair u 1 (failure Q t) = _
  rw [← P.sum,pair_sum_l,event]
  refine sum_congr rfl fun i _ => ?_
  rw [failure,BridgeWalsh.select,pair_sum_r]
  refine sum_congr rfl fun j _ => ?_
  split
  · rfl
  · simp [pair]

/-- Reversing the order of the tensor factors negates no amplitudes. -/
def reverse (u : ι × κ → ℂ) (i : κ × ι) := u (i.2,i.1)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Swapping tensor coordinates preserves vector energy. -/
lemma reversed : N₂ (reverse u) = N₂ u :=
  (HS.rect_sq (reverse u)).symm.trans ((HS.transpose_sq (HS.rect u)).trans (HS.rect_sq u))

/-- Swapping the state and both readouts preserves the corresponding event mass. -/
theorem reversed_event (r : A → B → Bool) :
    event (reverse u) Q P (fun j i => r i j) = event u P Q r := by
  rw [← HS.mass_left]
  exact HS.mass_right P Q u (fun j i => r i j)

end

/-! Dinur/paper/costpacked.tex and costreuse.tex. At a common vector
apply the list discrepancy bound to each losing recovered pair (sec:packed). -/
variable [Fintype Z] [DecidableEq F] (p : Draw Z)
  (f : Z → A → F) (g : Z → B → F)

/-- Lower bound on detecting unequal records by the short list. -/
def separation : ℝ := 1-2/262144

/-- Factor the common-event coefficient into detection and address loss. -/
lemma coefficient : W.γ = separation*(975/1000) := by norm_num [W.γ,separation]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Use the two-root collision bound or charge a failed local condition. -/
private lemma single {x : ℝ} (hx : 0 ≤ x) (i j k : Bool) (v w : Z → F)
    (h : i → j → k → p.E (fun z => if v z = w z then 1 else 0) ≤ 2/262144) :
    separation*(if i then x else 0) ≤
      (if !j then x else 0)+(if !k then x else 0)+
      p.E (fun z => if j && k && decide (v z ≠ w z) then x else 0) := by
  by_cases hj : j
  · by_cases hk : k
    · simp only [hj,hk,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,
        zero_add,decide_eq_true_eq]
      by_cases hi : i
      · have e := mul_le_mul_of_nonneg_right (h hi hj hk) hx
        have h' : p.E (fun z => if v z ≠ w z then x else 0) =
            x-p.E (fun z => if v z = w z then 1 else 0)*x := by
          rw [← p.scale']
          conv_rhs => lhs; rw [← p.const x]
          rw [← p.sub]
          refine p.cong fun z => ?_
          by_cases hv : v z = w z <;> simp [hv]
        rw [if_pos hi,h',separation]
        linarith only [e]
      · rw [if_neg hi,mul_zero]
        exact p.nn fun z => by split <;> first | exact hx | exact le_rfl
    · cases i <;> simp [hj,hk,p.const,separation] <;> linarith only [hx]
  · cases i <;> cases k <;> simp [hj,p.const,separation] <;> linarith only [hx]

variable [Fintype F]

/-- Detection after averaging the fresh 86-bit index. Both decoder measurements and the common
vector are fixed before the index. -/
theorem at_pair (b : A → B → Bool)
    (h : ∀ i j, b i j → s i → t j →
      p.E (fun z => if f z i = g z j then 1 else 0) ≤ 2/262144) :
    separation*event u P Q b ≤ N₂ (failL P s *ᵥ u)+N₂ (failR Q t *ᵥ u)+
      p.E (fun z => N₂ (Stack.mismatch P Q s t (f z) (g z) *ᵥ u)) := by
  rw [left_event P Q,right_event P Q]
  simp only [Stack.mismatch_event,event,p.sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => single p
    (pair_nn u (P.pos _) (Q.pos _)) _ _ _ (fun z => f z i) (fun z => g z j) (h i j)

end

/-! Dinur/paper/costpacked.tex, the address gap and the discrepancy
test at the common vector. An address can have zero probability (sec:packed). -/
variable {F A B X Y I J Z ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype I] [Fintype J] [Fintype Z] [Fintype F] [DecidableEq F]

/-- Only the independent old question law, recovery and discrepancy test are used in this part of
the argument. -/
structure Addresses (X Y A B I J Z F : Type) [Fintype X] [Fintype Y]
    [Fintype I] [Fintype J] [Fintype Z] [DecidableEq F] where
  G : Game X Y I J
  α : Draw X
  β : Draw Y
  p : Draw Z
  nonzero : G.total ≠ 0
  gap : G.qValue ≤ 1-975/1000
  free : ∀ x y, G.μ x y = α.w x*β.w y
  readX : X → A → I
  readY : Y → B → J
  f : X → Y → Z → A → F
  g : X → Y → Z → B → F
  s : A → Bool
  t : B → Bool
  detect : ∀ x y a b, reject G x y (readX x a) (readY y b) → s a → t b →
    p.E (fun z => if f x y z a = g x y z b then 1 else 0) ≤ 2/262144

namespace Addresses
variable (d : Addresses X Y A B I J Z F)
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (P : X → Projectors A ι) (Q : Y → Projectors B κ) (u : ι × κ → ℂ)

omit [Fintype A] [Fintype B] [Fintype F] in
/-- The address game average factors into its two independent laws. -/
lemma independent (v : X → Y → ℝ) : avg d.G v = d.α.E (fun x => d.β.E (v x)) := by
  simp only [avg,Draw.E,d.free,Finset.mul_sum,mul_assoc]

omit [Fintype F] in
/-- At any vector the address test rejects at least 0.975 times the vector mass. -/
theorem loss_bound :
    975/1000*N₂ u ≤ d.α.E fun x => d.β.E fun y =>
      event u (P x) (Q y) fun a b => reject d.G x y (d.readX x a) (d.readY y b) := by
  classical
  have h := common_loss d.G d.nonzero d.gap (fun x => BridgeHybrid.group (P x) (d.readX x))
    (fun y => BridgeHybrid.group (Q y) (d.readY y)) u
  simpa only [GapFormal.loss,d.independent,event_group] using h

/-- Count both failures. Each label is measured independently of the hash index at the common
vector, with arbitrary entanglement between sides. -/
theorem common :
    W.γ*N₂ u ≤ d.α.E (fun x => N₂ (failL (P x) d.s *ᵥ u))+
      d.β.E (fun y => N₂ (failR (Q y) d.t *ᵥ u))+
      d.α.E (fun x => d.β.E (fun y => d.p.E (fun z =>
        N₂ (Stack.mismatch (P x) (Q y) d.s d.t (d.f x y z) (d.g x y z) *ᵥ u)))) := by
  rw [coefficient,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (d.loss_bound P Q u)
    (by norm_num [separation] : 0 ≤ separation)).trans ?_
  have he := d.α.mono fun x => d.β.mono fun y =>
    at_pair (P x) (Q y) d.s d.t u d.p (d.f x y) (d.g x y)
      (fun a b => reject d.G x y (d.readX x a) (d.readY y b)) (d.detect x y)
  simpa only [d.β.scale,d.α.scale,d.β.add,d.α.add,d.β.const,d.α.const] using he

end Addresses

end Decoder
end MIPStar.GapFormal.ScalePrice
