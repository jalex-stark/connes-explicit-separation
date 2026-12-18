module

public import Connes.ClipQuery
public import Connes.WirePerfect

@[expose] public section
/-! CLIP §4. The positive certificate associates each question
with a grouping of one of the original four-outcome measurements. -/
namespace MIPStar.Connes.Clip

open Square Trit
variable {n m w l : ℕ}

/-- Each comparison points to a live occurrence of the sign on the right. -/
structure Origin (n m w : ℕ) where
  left : Fin n ⊕ Fin m
  pack : I → J
  hit : Fin w → Fin n × J

def consistent (c : Board n m) (o : Origin n m w) (x : Fin n) (j : J)
    (accept : J → K → Bool) : Bool :=
  match o.left with
  | .inl z => x == z && (List.finRange 4).all fun a => accept (o.pack a) (split j a)
  | .inr y => j == c.color y && (List.finRange 4).all fun a => (List.finRange 2).all fun b =>
      !c.check x y (label j b 0) a || accept (o.pack a) b

def certifies (c : Board n m) (p : Wire.Plan n w) (o : Fin l → Origin n m w)
    (r : Check l w) :=
  let t := (o r.x).hit r.y
  (p.addr t.1 t.2 == r.y) && Wire.live c t.1 t.2 &&
    consistent c (o r.x) t.1 t.2 r.accept

def honest (c : Board n m) (p : Wire.Plan n w) (s : Scheme l w)
    (o : Fin l → Origin n m w) := (rules s).all (certifies c p o)

theorem occurrence {c : Board n m} {p : Wire.Plan n w} {o : Fin l → Origin n m w}
    {s : Scheme l w} (e : honest c p s o = true) {r : Check l w} (h : r ∈ rules s) :
    ∃ x j, p.addr x j = r.y ∧ Wire.live c x j = true ∧
      consistent c (o r.x) x j r.accept = true := by
  have f := List.all_eq_true.mp e r h
  simp only [certifies,Bool.and_eq_true,beq_iff_eq] at f
  exact ⟨_,_,f.1.1,f.1.2,f.2⟩

theorem by_gate {c : Board n m} {o : Origin n m w} {x z : Fin n} {j : J}
    {f : J → K → Bool} (g : o.left = .inl z) (e : consistent c o x j f = true)
    {a : I} {r : K} (h : f (o.pack a) r = false) : x = z ∧ split j a ≠ r := by
  simp only [consistent,g,Bool.and_eq_true,beq_iff_eq] at e
  refine ⟨e.1,?_⟩
  intro t
  have v := List.all_eq_true.mp e.2 a (by simp)
  rw [t,h] at v
  contradiction

theorem by_box {c : Board n m} {o : Origin n m w} {x : Fin n} {y : Fin m} {j : J}
    {f : J → K → Bool} (g : o.left = .inr y) (e : consistent c o x j f = true)
    {a : I} {r : K} (h : f (o.pack a) r = false) :
    j = c.color y ∧ c.check x y (label j r 0) a = false := by
  simp only [consistent,g,Bool.and_eq_true,beq_iff_eq] at e
  have v := List.all_eq_true.mp (List.all_eq_true.mp e.2 a (by simp)) r (by simp)
  exact ⟨e.1,by simpa only [h,Bool.or_false,Bool.not_eq_true'] using v⟩

#print axioms occurrence

end MIPStar.Connes.Clip
