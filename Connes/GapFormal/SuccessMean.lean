import Connes.GapFormal.LastVector
import Connes.GapFormal.RootBudget
import Connes.GapFormal.ImageStage

/-! Dinur/paper/costdirect.tex eq:twosquare, costreuse.tex. The two
success costs are charged on the true full marginals. Only the RMS of
their two transcript errors enters the result. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open Real
namespace Stack
variable {A ι : Type} [Fintype A] [Fintype ι]
  (H K : Stack A ι) (u v : ι → ℂ)


/-- Interchanging players preserves the mismatch projection (eq:twosquare). -/
lemma miss_symm (h : H.Across K) : H.miss K = K.miss H := by
  rw [miss,miss,live,live,h.both,paired,paired]
  exact congrArg (_ - ·) (sum_congr rfl fun a _ => h a a)

/-- Interchanging players and vectors preserves the comparison distance (eq:twosquare). -/
lemma dist_symm (h : H.Across K) : H.dist K u v = K.dist H v u := by
  unfold dist
  refine sum_congr rfl fun a _ => ?_
  rw [h.lump,h.symm.lump,flip_sub]

variable {X Y B L : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [Fintype B] [Fintype L] [DecidableEq L] [DecidableEq ι]
  {κ : Type} [Fintype κ] [DecidableEq κ]
  {G : Game X Y A B} {t : Tariff} (b : Fees t)
  (S : Exposure G b.price ι κ) (x : X) (y : Y) (f : A → L) (g : B → L)

/-- The cross-test price covers half the dual comparison (eq:twosquare). -/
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

/-- Average both success discrepancies together with the cross error (eq:twosquare). -/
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

#print axioms Stack.cross
#print axioms Stack.miss_symm
#print axioms mean_success
end MIPStar.GapFormal.ScalePrice
