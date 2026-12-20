import Connes.GapFormal.ForwardChange

/-! Dinur/paper/costcoherent.tex eq:shortprefix. The four changes
used by either physical placement of a prefix. All are paid by the
one active measured cost at the same pair. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Forward
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {R E : Op ι}
  {z u v : ι → ℂ} {k T U V : ℝ} {price : J → Penalty}

omit [DecidableEq ι] in
/-- Transfer rejection to one local vector using its loss and displacement charge
(eq:shortprefix). -/
lemma one_change (hr : Orth R) (he : Orth E) (hc : R*E = E*R) (hz : R *ᵥ z = z)
    (ht : Support k T) (hp : Funds price 1 (1/(k*T-1)) T)
    (cu : Cost price (N₂ (z-u)) (N₂ (R *ᵥ (z-u))) U) :
    N₂ (E *ᵥ u) ≤ T*(k*N₂ (E *ᵥ z)+U) := by
  have e := projected_event hr he hc hz (t:=1/(k*T-1)+1)
    (by linarith only [ht.positive]) u
  rw [Moving.weight,add_sub_cancel_right,Support.inverse] at e
  linarith only [e,hp.use cu (sq_nonnegative _)]

end Forward

namespace Stack
variable {X Y A B ι κ L : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype L] [DecidableEq L] {G : Game X Y A B} {t : Tariff} (b : Fees t)
  (S : Exposure G b.price ι κ) (x : X) (y : Y) (f : A → L) (g : B → L)

/-- Both directions of the full/prefix transfer and both disagreement costs on the corresponding
one-prompt vectors (eq:shortprefix). -/
theorem prefix_change (sep : Signal.Separate S)
    (h : ∀ u v, G.V x y u v = true → f u = g v) :
    let E := miss (readL (S.P x) f) (readR (S.Q y) g)
    let R := S.both x y
    let z := b.TK*(t.k*Signal.loss S x y+S.D x y)
    N₂ (S.v y-(1-E) *ᵥ (R *ᵥ S.u x)) ≤ z ∧
    N₂ (S.u x-(1-E) *ᵥ (R *ᵥ S.v y)) ≤ z ∧
    N₂ (E *ᵥ S.u x) ≤ z ∧ N₂ (E *ᵥ S.v y) ≤ z := by
  obtain ⟨U,V,hd,cu,cv⟩ := sep x y
  have hu := (sq_nonnegative _).trans cu.full
  have hv := (sq_nonnegative _).trans cv.full
  let j := fun a c => decide (f a ≠ g c)
  let E := losing (S.P x) (S.Q y) j
  have hi : N₂ (E *ᵥ S.z x y) ≤ Signal.loss S x y :=
    restrict_event (good:=G.V x y) (S.P x) (S.Q y) j (fun a c e => by simp [j,h a c e]) _
  have he := losing_orth (S.P x) (S.Q y) j
  have hc := losing_comm (S.P x) (S.Q y) j
  have ht := (b.short.funds.pos.trans b.short.funds.cost).le
  have hp := S.orth x y
  have hz := S.fix_z x y
  dsimp only
  rw [read_miss,hd]
  change N₂ (S.v y-(1-E) *ᵥ (S.both x y *ᵥ S.u x)) ≤ _ ∧
    N₂ (S.u x-(1-E) *ᵥ (S.both x y *ᵥ S.v y)) ≤ _ ∧
    N₂ (E *ᵥ S.u x) ≤ _ ∧ N₂ (E *ᵥ S.v y) ≤ _
  refine ⟨?_,?_,?_,?_⟩
  · exact (Forward.transfer hp he hc hz b.short b.fee.2.2 b.prefix_cost b.half cu cv).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hi t.pos.1.le) _) ht)
  · refine (Forward.transfer hp he hc hz b.short b.fee.2.2 b.prefix_cost b.half cv cu).trans ?_
    rw [add_comm V U]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hi t.pos.1.le) _) ht
  · exact (Forward.one_change hp he hc hz b.short b.prefix_cost cu).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hi t.pos.1.le)
        (le_add_of_nonneg_right hv)) ht)
  · exact (Forward.one_change hp he hc hz b.short b.prefix_cost cv).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hi t.pos.1.le)
        (le_add_of_nonneg_left hu)) ht)

end Stack
#print axioms Forward.one_change
#print axioms Stack.prefix_change
end MIPStar.GapFormal.ScalePrice
