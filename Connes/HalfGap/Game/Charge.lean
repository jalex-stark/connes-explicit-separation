import Connes.HalfGap.Base
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.FlagBounds

/-! costlinden.tex. Charge the first two changes to the two marginal masses. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {D T O H X Y A B I J L R : Type}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype A] [Fintype B]
  {G : D → Game X Y A B} {x : I → D → X} {y : J → D → Y}
variable (S : Play I J D A B ι κ)
local notation "UI" => Draw.uniform I
local notation "UJ" => Draw.uniform J
variable [Fintype O] [Fintype H] {c : ℝ} (W : GapFormal.Power.Screen H D T O c)

/-- Probability of reporting at both endpoints and passing the random screen. -/
def planeProb (G : D → Game X Y A B) (x : I → D → X) (y : J → D → Y) :=
  W.μ.E (fun h => sample S G x y (hit (W.see h)))

/-- Failure on the screen is counted only when both endpoints report. -/
lemma plane_bounds :
    0 ≤ planeProb S W G x y ∧ planeProb S W G x y ≤ sample S G x y (fun _ => 1) := by
  unfold planeProb
  rw [avg_sample]
  constructor
  · refine nonneg S fun b => ?_
    simpa only [Draw.const] using (W.μ.mono
      (f:=fun _ => (0:ℝ)) (g:=fun h => hit (W.see h) b)
      fun h => by simp only [hit]; split <;> norm_num)
  · refine mono S fun b => ?_
    simpa only [Draw.const] using (W.μ.mono
      (f:=fun h => hit (W.see h) b) (g:=fun _ => (1:ℝ))
      fun h => by simp only [hit]; split <;> norm_num)

/-- Nonnegative sum of the two marginal masses, without normalizing the state. -/
lemma sides : 0 ≤ sA S + sB S := by
  apply add_nonneg
  · unfold sA
    rw [← (UI).const 0]
    exact (UI).mono fun i => pair_nn _ (sum_nonneg fun u _ => (S.alice i).pos u) zero_le_one
  · unfold sB
    rw [← (UJ).const 0]
    exact (UJ).mono fun j => pair_nn _ zero_le_one (sum_nonneg fun w _ => (S.bob j).pos w)
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype L] [Fintype R]
  [Fintype T] [Nonempty A] [Nonempty B] {δ : D → ℝ} {r : ℝ}

/-- Variance form of the abstention bound. The budget c is the coarse screen constant. -/
theorem two_sides (a : ∀ h, Refill (W.see h) (W.rest h) x L)
    (b : ∀ h, Refill (W.see h) (W.rest h) y R)
    (g : ∀ d, Free (G d)) (cmp : ∀ d, Comparison (G d))
    (ht : ∀ d, (G d).total ≠ 0) (hq : ∀ d, (G d).qValue ≤ 1-δ d)
    (hd : ∀ d, 0 ≤ δ d) (hr : 0 < r) (hu : r ≤ 1)
    {t e f : ℝ} (htot : ∀ h, t ≤ ∑ o, δ (W.rest h o))
    (hp : 0 < r*(1-r)*t+2*r) (he : 2*r ≤ (r*(1-r)*t+2*r)*e)
    (hf : (1-r)*c ≤ (r*(1-r)*t+2*r)*(f-1)) :
    let P := planeProb S W G x y
    let U := sample S G x y (fun _ => 1)
    U ≤ e*((sA S+sB S)/2)+f*(U-P) := by
  have ha := averaged S W a b g cmp ht hq hd hr hu htot
  have h₁ := mul_le_mul_of_nonneg_right he (sides S)
  have h₂ := mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr
    (plane_bounds (G:=G) (x:=x) (y:=y) S W).2)
  dsimp only at ha ⊢
  unfold planeProb at h₂ ⊢
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₁,h₂,ha]

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. Outside positions after restricting to opposite roles. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {D O : Type} [Fintype D] [Fintype O]

/-- Gaps on the image of an injection, allowing up to n unselected sites in total. -/
lemma outside_gap (u : O → D) (hu : Function.Injective u) (sel : D → Prop)
    [DecidablePred sel] {n m : ℕ} (hc : (univ.filter fun d => ¬ sel d).card ≤ n)
    (h : n+m ≤ Fintype.card O) {δ : ℝ} (hd : 0 ≤ δ) :
    m*δ ≤ ∑ o, if sel (u o) then δ else 0 := by
  have hp : (univ.filter fun o => ¬sel (u o)).card ≤ n := by
    rw [← card_image_of_injective _ hu]
    refine (card_le_card ?_).trans hc
    intro z hz
    obtain ⟨o,l,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp l).2⟩
  have t := card_filter_add_card_filter_not (s:=univ) (fun o => sel (u o))
  rw [card_univ] at t
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show
    m ≤ (univ.filter fun o => sel (u o)).card by omega)) hd
open ScalePrice ScalePrice.Wire
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- For two distinct colors at most half the sites have the same role. -/
lemma half_gap (q : Fintype.card F = 128)
    (sel : Power.Site (Fin 3) F → Prop) [DecidablePred sel]
    (hc : (univ.filter fun d => ¬ sel d).card ≤ 134217728)
    (h : Aff (Fin 3) F) {δ : ℝ} (hd : 0 ≤ δ) :
    132120576*δ ≤ ∑ o, if sel ((inspect (Fin 3) F).rest h o) then δ else 0 := by
  simpa only [Nat.cast_ofNat] using outside_gap (outside h) (outside_inj h) sel
    (n:=134217728) (m:=132120576) hc (by rw [outside_count,q,Fintype.card_fin]; norm_num) hd

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. The abstention bound for the actual quadratic address distribution. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
open ScalePrice ScalePrice.Wire
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {C X : Type} [AddCommGroup C] [Fintype C] [Fintype X] [Nonempty X]
  {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (d : Power.Projection F C X)
variable (S : Play (Power.Address (Fin 3) F C) (Power.Address (Fin 3) F C)
    (Power.Site (Fin 3) F) A B ι κ)
  {G : Power.Site (Fin 3) F → Game X X A B} {sel : Power.Site (Fin 3) F → Prop} [DecidablePred sel]

/-- The Gram estimate gives both rounded coefficients with the coarse incidence
constant 128. No norm or completeness assumption on the state or the reports. -/
theorem planes_bound (q : Fintype.card F = 128)
    (hc : (univ.filter fun t => ¬ sel t).card ≤ 134217728)
    (g : ∀ t, Free (G t)) (cmp : ∀ t, Comparison (G t)) (ht : ∀ t, (G t).total ≠ 0)
    (hq : ∀ t, (G t).qValue ≤ 1-(if sel t then 0.38562/5218.376 else 0)) :
    let P := HalfGap.planeProb S (Power.inspect (Fin 3) F) G (Power.word d) (Power.word d)
    let U := HalfGap.sample S G (Power.word d) (Power.word d) (fun _ => 1)
    U ≤ 0.002249*((sA S+sB S)/2)+1.015863*(U-P) := by
  refine two_sides S (Power.inspect (Fin 3) F) (refill d) (refill d) g cmp ht hq
    (fun t => by split <;> norm_num) (r:=9/10) (by norm_num) (by norm_num)
    (fun h => half_gap q sel hc h (by norm_num)) ?_ ?_ ?_
  · norm_num
  · norm_num
  · rw [q]
    norm_num

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. Finite play for the two orderings of a selected position. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice ScalePrice.Decoder Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgeJoin Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {X A : Type} [Fintype X] [Fintype A] [Nonempty X]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Exchange the measurements and reverse the coordinates of the state. -/
def turn (S : QStrategy X X A A ι κ) : QStrategy X X A A κ ι where
  ψ := reverse S.ψ
  alice := S.bob
  bob := S.alice
  norm_ψ := by
    refine Eq.trans ?_ S.norm_ψ
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun i => rfl)

omit [Fintype X] [Nonempty X] in
/-- Turning exchanges both questions and both answers. -/
lemma turn_corr (S : QStrategy X X A A ι κ) (x y : X) (a b : A) :
    (turn S).corr x y a b = S.corr y x b a :=
  Grove.flip_pair S.ψ _ _
variable {G : Game X X A A}

/-- Free game with the opposite order of the two roles. -/
def other (G : Game X X A A) := freeGame fun x y a b => G.V y x b a

/-- Exchange of roles does not raise the finite value. -/
lemma other_le (g : Free G) : (other G).qValue ≤ G.qValue := by
  apply Game.qValue_le _ G.qValue_nonneg
  intro ι κ _ _ _ _ S
  refine le_trans ?_ (G.le_qValue (turn S))
  change GapFormal.avg (other G) (fun x y => ∑ a, ∑ b, if G.V y x b a then S.corr x y a b else 0) ≤
    GapFormal.avg G (fun x y => ∑ a, ∑ b, if G.V x y a b then (turn S).corr x y a b else 0)
  have k : Free (other G) := uniform _
  rw [k.avg,g.avg,Draw.flip]
  apply le_of_eq
  refine Draw.cong _ fun x => Draw.cong _ fun y => ?_
  simp only [turn_corr]
  rw [sum_comm]

omit [Fintype A] [Nonempty X] in
/-- The opposite order reverses the equality, preserving the comparison property. -/
lemma other_cmp (h : Comparison G) : Comparison (other G) := by
  obtain ⟨K,_,s,t,c⟩ := h
  exact ⟨K,inferInstance,fun x y => t y x,fun x y => s y x,
    fun x y a b => (c y x b a).trans eq_comm⟩

end MIPStar.GapFormal.HalfGap
end
