module

public import Connes.WirePins
public import Connes.TritViews

@[expose] public section
/-! WIRE §2. A sign query is answered with the corresponding two-sided
box. The label on each side is the exact ratio of the potential values.
This also permits partial occurrences, for which the unused label comes
from the same gate. -/
namespace MIPStar.Connes.Wire

open Square Trit
open Win hiding K size
noncomputable section

variable {n m w : ℕ} (c : Board n m) (s : Plan n w) {G : Type} [Group G]
  (z : Fin m → K → G) (v : Fin n → I → G)

def send (q : Fin n × J) (b : I) : K :=
  Trit.bit (colsign b q.2 (mode c q.1))

def right (q : Fin n × J) (b : I) : H G →L[ℂ] H G :=
  effect .R (boxPot q.2 (edgeValue c v q.1 q.2)) 2 (bob (some q.2) q.2 b)

/-- Original gate and shadow measurements on Alice's side.
The representative occurrence determines Bob's measurement. -/
def exactPlay (l : G) (hl : l ≠ 1) : CoStrategy (A n m) (Fin w) I I (H G) where
  ψ := state l
  norm_ψ := state_norm l hl
  alice x a := effect .L (potential c z v x) (Trit.scale c x) (view c x a)
  bob y b := right c v (s.rep y) b
  alice_pos x a := effect_pos .L _ (view_complete c x).pos _
  bob_pos _ _ := effect_pos .R _ (by decide : (0 : ℤ) < 2) _
  alice_sum x := effect_sum .L _ (view_complete c x)
  bob_sum _ := effect_sum .R _ (bob_complete _ _)
  comm _ _ _ _ := commute _ _ _ _ _ _

variable {c s z v} {l : G}

attribute [local irreducible] effect in
theorem identify (u : ∀ y j, c.col y = some j → ∀ p, z y p = 1) (h : c.Fits l z v)
    (g : valid c s = true) (x : Fin n) (j : J) (e : live c x j = true) (b : I) :
    send c (s.rep (s.addr x j)) b = send c (x,j) b ∧
    right c v (s.rep (s.addr x j)) b = right c v (x,j) b := by
  obtain ⟨t,a,k⟩ := address_value u h (pins g x j e)
  constructor
  · simp only [send,t,a]
  · rw [t] at k
    simp only [right,k,t]

theorem send_sign {x : Fin n} {j : J} (e : c.row x = none) (b : I) :
    send c (x,j) b = Trit.bit (sign b 1) := by
  simp [send,mode,e,colsign]

theorem send_phase {j : J} (b : I) :
    send c (c.X 0,j) b = phase j (side (some j) b) := by
  simp only [send,mode,c.rowX,Option.getD_some,physical]

attribute [local irreducible] effect in
theorem zero_row (h2 : l*l = 1) (hc : ∀ g : G, l*g = g*l)
    (x : Fin n) (j : J) (a b : I) (f : split j a ≠ send c (x,j) b) :
    effect .L (rowPot (c.row x) (v x)) (Win.size ((c.row x).getD 1))
      (Win.alice ((c.row x).getD 1) a) (right c v (x,j) b (state l)) = 0 := by
  have q : sign a j ≠ colsign b j (mode c x) := fun e => f (congrArg Trit.bit e)
  unfold right
  cases t : c.row x with
  | some i =>
    rw [mode,t,Option.getD_some] at q
    refine forbidden_zero l h2 hc _ _ _ _ _ ?_ _ _ (.magic i j rfl rfl q)
    intro r e
    obtain rfl := Option.some.inj e
    exact ⟨rfl,frame_value t j⟩
  | none =>
    rw [mode,t,Option.getD_none] at q
    have g : sign a j ≠ sign b 1 := by simpa [colsign] using q
    change effect .L (v x) (Win.size 1) (Win.alice 1 a)
      (effect .R (boxPot j (edgeValue c v x j)) 2
        (edgeVec j (side (some j) b) b) (state l)) = 0
    apply edge_zero h2 hc _ _ _ _ _ _ _ false
    · simp only [edgeValue,t,rowPot,ite_true,Bool.false_eq_true,ite_false,one_mul]
    · apply gate_signs
      simpa using g

#print axioms exactPlay
#print axioms identify
#print axioms zero_row

end
end MIPStar.Connes.Wire
