import Connes.Phase3Gap.PointForce
import Connes.Phase3Small.BeamOld
import Connes.ClipTurn

/-! A moved row reports its first sign and, only on the true branch,
its second sign. Keep all original columns and both pin locations. -/
namespace MIPStar.Connes.Phase3Gap.Branch
open Square Win Weft
variable {n m l t : ℕ} (s : Layout n l t) (c : Board n m)
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def split (r : MyRow n l) (x : Fin l) (a b : I) : Bool :=
  r.first.test x a b && (!sign b r.first.axis || r.last.test x a b)

def play : Play l (m+t) where
  choices := (s.board c).choices
  check x y a b := Sum.elim
    (fun _ => (s.board c).check x y a b)
    (fun i => split (s.moved i) x a b) (finSumFinEquiv.symm y)

theorem old (x : Fin l) (y : Fin m) (a b : I) :
    (play s c).check x (Fin.castAdd t y) a b = (s.board c).check x (Fin.castAdd t y) a b := by
  change (play s c).check x (finSumFinEquiv (.inl y)) a b = _
  simp only [play,Equiv.symm_apply_apply,Sum.elim_inl]
  rfl

theorem moved (x : Fin l) (i : Fin t) (a b : I) :
    (play s c).check x (Fin.natAdd m i) a b = split (s.moved i) x a b := by
  change (play s c).check x (finSumFinEquiv (.inr i)) a b = _
  simp only [play,Equiv.symm_apply_apply,Sum.elim_inr]

theorem weak (x : Fin l) (y : Fin (m+t)) (a b : I)
    (h : (play s c).check x y a b = false) : (s.board c).check x y a b = false := by
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
  cases y with
  | inl y => exact (old s c x y a b).symm.trans h
  | inr i =>
    change (play s c).check x (Fin.natAdd m i) a b = false at h
    change (s.board c).check x (Fin.natAdd m i) a b = false
    rw [moved,split] at h
    rw [s.sent,MyRow.test]
    cases e : (s.moved i).first.test x a b <;> cases f : (s.moved i).last.test x a b <;> simp [e,f] at h ⊢

theorem good (h : Double.Good (s.board c)) : Double.Good (play s c) := by
  obtain ⟨E,_,_,_,S,hs⟩ := h
  refine ⟨E,inferInstance,inferInstance,inferInstance,S,?_⟩
  rintro x (y|i) a b e
  · exact hs x (.inl y) a b (weak s c x y a b e)
  · exact hs x (.inr i) a b e

def linked (i : Fin t) (y : Fin m) (j : J) : Prop :=
  let g := (s.moved i).last
  y ∈ c.choices (s.origin g.index) ∧ ∀ a b, c.check (s.origin g.index) y a b = true →
    sign a g.axis = sign b j

instance (i : Fin t) (y : Fin m) (j : J) : Decidable (linked s c i y j) := by
  unfold linked
  dsimp
  infer_instance

def ready (z : Fin t → Fin m × J) : Prop :=
  ∀ i, linked s c i (z i).1 (z i).2

instance (z : Fin t → Fin m × J) : Decidable (ready s c z) := by
  unfold ready
  infer_instance

def preserve (y : Fin (m+t)) (b b' : I) : Prop :=
  Sum.elim (fun _ => b = b') (fun i =>
    let r := s.moved i
    sign b r.first.axis = sign b' r.first.axis ∧
    (sign b r.first.axis = true → sign b r.last.axis = sign b' r.last.axis))
    (finSumFinEquiv.symm y)

instance (y : Fin (m+t)) (b b' : I) : Decidable (preserve (m:=m) s y b b') := by
  unfold preserve
  cases finSumFinEquiv.symm y <;> dsimp <;> infer_instance

theorem same (x : Fin l) (y : Fin (m+t)) (a b b' : I) (h : preserve s y b b') :
    (play s c).check x y a b' = (play s c).check x y a b := by
  unfold preserve at h
  simp only [play]
  cases ee : finSumFinEquiv.symm y with
  | inl j =>
    simp only [ee,Sum.elim_inl] at h ⊢
    rw [h]
  | inr i =>
    simp only [ee,Sum.elim_inr] at h ⊢
    obtain ⟨v,w⟩ := h
    unfold split Face.test
    rw [← v]
    cases e : sign b (s.moved i).first.axis with
    | false => simp
    | true => rw [w e]

#print axioms good
#print axioms same
end MIPStar.Connes.Phase3Gap.Branch
