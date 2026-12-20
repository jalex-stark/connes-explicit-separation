import Connes.GapFormal.QuadFiber

/-! costpower.tex eq:quadratic. Recover the original play and average the affine estimates. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {D T O H X Y A B I J L R : Type}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype A] [Fintype B]
  {G : Game X Y A B} {x : I → D → X} {y : J → D → Y}
  (S : QStrategy I J (D → A) (D → B) ι κ)
local notation "UI" => Draw.uniform I
local notation "UJ" => Draw.uniform J

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype L] [Fintype R]
  {s : T → D} {u : O → D}
  (a : Refill s u x L) (b : Refill s u y R)


variable [Fintype O] [Fintype T] [Nonempty A] [Nonempty B] {δ r : ℝ}

include a b in
/-- Average the fixed-word charge over the original play (eq:quadratic). -/
theorem conditional (g : Free G) (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) :
    Fintype.card O * (r*(1-r)*δ) * sample S G x y (hit s) -
      (1-r)*sample S G x y (fun m => hit s m * count u m) ≤
    2*r*(1-sample S G x y (hit s)) := by
  have e := (UI).mono fun i => (UJ).mono fun j =>
    fiber_charge S a b g cmp ht hq hd hr hu i j
  simp only [Draw.sub,Draw.scale,Draw.const,restore_play] at e
  exact e

variable [Fintype H] {c : ℝ} (W : Screen H D T O c)

omit [Fintype T] [Nonempty A] [Nonempty B] in
omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
/-- Average the conditional comparison over the inspection law (eq:quadratic). -/
lemma incident :
    W.μ.E (fun i => sample S G x y (fun m => hit (W.see i) m * count (W.rest i) m)) ≤
    c*(1-W.μ.E (fun i => sample S G x y (hit (W.see i)))) := by
  rw [avg_sample,avg_sample,← charge]
  exact mono S W.bound

/-- Average the screen bound. It suffices to exhibit a locally uniform refresh of each one of the
two addresses (eq:quadratic). -/
theorem averaged (a : ∀ h, Refill (W.see h) (W.rest h) x L)
    (b : ∀ h, Refill (W.see h) (W.rest h) y R)
    (g : Free G) (cmp : Comparison G) (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) :
    let P := W.μ.E (fun i => sample S G x y (hit (W.see i)))
    Fintype.card O * (r*(1-r)*δ) * P ≤ ((1-r)*c + 2*r)*(1-P) := by
  have e := W.μ.mono fun i => conditional S (a i) (b i) g cmp ht hq hd hr hu
  rw [Draw.sub,Draw.scale,Draw.scale,Draw.scale,Draw.sub,Draw.const] at e
  have l := mul_le_mul_of_nonneg_left (incident (G:=G) (x:=x) (y:=y) S W)
    (sub_nonneg.mpr hu)
  dsimp only
  linarith only [l,e]

#print axioms conditional
#print axioms incident
#print axioms averaged
end MIPStar.GapFormal.Power
