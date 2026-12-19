import Connes.Phase3Small.TideBasics

/-! Separate transport costs for the representative edges used to transfer
a row and the two pins that read it. The latter enter the commutator linearly.
The commutator identity is the one in Phase3Gap/TightTurn. -/
namespace MIPStar.Connes.Phase3Small.Tide
open Square Weft Matrix Finset
open Win (sign)
open Mux (Meter)
variable {n m l t d k : ℕ} {w : Mask} (r : w.p.Centers)
    (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

def Direct (x : Fin l) (y : Fin (m+t)) : Prop :=
  s.p.pass x y = s.p.x x ∧ Coast.hitCost (w:=w) r (s.p.x x) (s.p.y y) ≤ 260000
instance (x : Fin l) (y : Fin (m+t)) : Decidable (Direct (w:=w) r s x y) := by
  unfold Direct; infer_instance

def reliable (x : Fin l) : Bool :=
  ((u.board c).choices x).all (fun y => decide (Direct (w:=w) r s x y))

def pin (i : Fin t) (f : Face l) : ℕ :=
  Coast.matchCost (w:=w) r (s.p.x f.index) (s.p.y (Fin.natAdd m i))

def Ready : Prop := ∀ i,
  reliable (w:=w) r s u c (u.moved i).first.index = true ∧
  reliable (w:=w) r s u c (u.moved i).last.index = true ∧
  pin (w:=w) r s i (u.moved i).first + pin (w:=w) r s i (u.moved i).last ≤ 550000

instance : Decidable (Ready (w:=w) r s u c) := by unfold Ready; infer_instance

theorem get {x : Fin l} (e : reliable (w:=w) r s u c x = true)
    {y : Fin (m+t)} (v : y ∈ (u.board c).choices x) : Direct (w:=w) r s x y :=
  of_decide_eq_true ((List.all_eq_true.mp e) y v)

noncomputable section
variable {r s u c} {T : Rect d k} {δ : ℝ}
    (D : Coast.Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Ready (w:=w) r s u c)

def left (x : Fin l) : Obs d := plain (D.a (s.p.x x))
def right (y : Fin (m+t)) : Obs k := plain (D.b (s.p.y y))

include h
theorem mirror (i : Fin t) (f : Face l) (e : f = (u.moved i).first ∨ f = (u.moved i).last)
    (a : I) (v : reliable (w:=w) r s u c f.index = true) :
    Square.Close ((pin (w:=w) r s i f : ℝ)/10*δ) (readBit (left D) f a*T)
      (T*part (right D (Fin.natAdd m i)) f.axis (sign a f.axis)) := by
  have z := u.used c f.index i (by rcases e with e|e <;> simp [Layout.uses,e])
  obtain ⟨l,k⟩ := direct h _ _ z (get _ _ _ _ v z).1
  unfold readBit left right
  rw [part_tag,part_tag]
  refine D.agrees _ _ l _ _ ?_ _
  intro x y p
  have q := k _ _ p
  rw [u.sent] at q
  have g : sign x f.axis = sign y f.axis := by
    rcases e with e|e <;> subst f <;> simp [MyRow.test,Face.test] at q <;> tauto
  simp [enc,g]

def meter (P : Obs d) : Meter I d :=
  ⟨P.P,P.ok.adj,P.ok.idem,P.ok.orth,P.ok.total⟩

def slim (P : Obs d) (j : J) : Meter Bool d := (meter P).post (fun a => sign a j)

omit h in
theorem slim_proj (P : Obs d) (j : J) (p : Bool) :
    (slim P j).P p = part P j p := by
  rw [Weft.expand,Finset.sum_filter]
  rfl

omit h in
theorem move (P : Obs d) (Q : Obs k) (j : J) (p : Bool) (X : Rect d k) :
    size (part P j p * X - X * part Q j p) ≤ size X := by
  rw [← slim_proj,← slim_proj]
  exact Phase3Small.bit_le _ _ _ _

omit h in
theorem change_order {P R : Obs d} {Q : Obs k} {i j : J} {p q : Bool} {ε ρ : ℝ}
    (g : Square.Close ε (part P i p*T) (T*part Q i p))
    (v : Square.Close ρ (part R j q*T) (T*part Q j q)) :
    Square.Close (ε+ρ) (part R j q * part P i p * T) (part P i p * part R j q * T) := by
  let X := part P i p*T - T*part Q i p
  let Y := part R j q*T - T*part Q j q
  have eq : part R j q * part P i p * T - part P i p * part R j q * T =
      (part R j q*X - X*part Q j q) - (part P i p*Y - Y*part Q i p) := by
    simp only [X,Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    rw [part_comm Q i j p q]
    abel
  rw [Square.Close,eq]
  apply le_trans (Square.size_sub_le _ _)
  exact add_le_add ((move R Q j q _).trans g) ((move P Q i p _).trans v)

include ready in
theorem turn (i : Fin t) (a : I) :
    let z := u.moved i
    Square.Close (55000*δ) (readBit (left D) z.last a * readBit (left D) z.first a * T)
      (readBit (left D) z.first a * readBit (left D) z.last a * T) := by
  obtain ⟨v,z,g⟩ := ready i
  have p := mirror D h i _ (.inl rfl) a v
  have q := mirror D h i _ (.inr rfl) a z
  apply (change_order p q).mono
  have t' : (pin (w:=w) r s i (u.moved i).first : ℝ) + pin (w:=w) r s i (u.moved i).last ≤ 550000 :=
    by exact_mod_cast g
  linarith only [mul_le_mul_of_nonneg_right t' D.nonneg]

#print axioms turn
end
end MIPStar.Connes.Phase3Small.Tide
