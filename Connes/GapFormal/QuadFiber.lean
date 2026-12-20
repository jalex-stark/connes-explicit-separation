import Connes.GapFormal.QuadScore

/-! costpower.tex eq:quadratic. Refresh the addresses while fixing both exposed words. -/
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


/-- One pair of centers and a random shift for each player (eq:quadratic). -/
def fiber (G : Game X Y A B) (i : I) (j : J) (f : (D → Bool) → ℝ) :=
  prob a.p b.p S.ψ (fun l => S.alice (a.go i l)) (fun r => S.bob (b.go j r))
    (fun l r v w => f (profile G x y (a.go i l) (b.go j r) v w))

omit [Fintype D] [DecidableEq D] in
/-- Independent address refresh preserves the joint uniform law (eq:quadratic). -/
lemma steady (F : I → J → ℝ) :
    (UI).E (fun i => (UJ).E (fun j => a.p.E fun l => b.p.E fun r => F (a.go i l) (b.go j r))) =
      (UI).E fun i => (UJ).E (F i) := by
  rw [← a.steady (fun i => (UJ).E (F i))]
  refine (UI).cong fun i => ?_
  rw [(UJ).flip]
  exact a.p.cong fun l => b.steady (F (a.go i l))

/-- Averaging refreshed strategies recovers the original sampled play (eq:quadratic). -/
lemma restore_play (f : (D → Bool) → ℝ) :
    (UI).E (fun i => (UJ).E fun j => fiber S a b G i j f) = sample S G x y f :=
  steady a b (fun i j => ∑ v, ∑ w, f (profile G x y i j v w) * S.corr i j v w)

variable [Fintype O] [Fintype T] [Nonempty A] [Nonempty B] {δ r : ℝ}

/-- Charge the uninspected failures conditional on fixed exposed words (eq:quadratic). -/
theorem fiber_charge (g : Free G) (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) (i : I) (j : J) :
    Fintype.card O * (r*(1-r)*δ) * fiber S a b G i j (hit s) -
      (1-r)*fiber S a b G i j (fun m => hit s m * count u m) ≤
    2*r*(1-fiber S a b G i j (hit s)) := by
  obtain ⟨K,_,d,e,c⟩ := cmp
  let m := fun v : D → A => fun t => d (x i (s t)) (y j (s t)) (v (s t))
  let n := fun w : D → B => fun t => e (x i (s t)) (y j (s t)) (w (s t))
  have ok (l : L) (k : R) (v : D → A) (w : D → B) :
      hit s (profile G x y (a.go i l) (b.go j k) v w) =
        if m v = n w then 1 else 0 := by
    simp only [hit,profile,c,a.fixed,b.fixed,m,n,funext_iff]
  have norm : BridgeJoin.sq S.ψ = 1 := by rw [BridgeJoin.sq,S.norm_ψ,Complex.one_re]
  have z := flags S.ψ (fun l => S.alice (a.go i l)) (fun k => S.bob (b.go j k)) m n
    (fun o v => v (u o)) (fun o w => w (u o)) g ht hq hd hr hu norm (a.fresh i) (b.fresh j)
  simp only [fiber,ok,ite_mul,one_mul,zero_mul]
  exact z

#print axioms restore_play
#print axioms fiber_charge
end MIPStar.GapFormal.Power
