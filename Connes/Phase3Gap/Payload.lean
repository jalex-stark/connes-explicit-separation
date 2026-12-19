import Connes.Phase3Gap.Layer
import Connes.Tradeoff.Single

/-! Recover a four-answer payload from a sparse single-square layout. The same
argument will serve when a further outer layer hides some comparisons. -/
namespace MIPStar.Connes.Phase3Gap
open Square Matrix AltPort Finset Mux Crown
open Tradeoff.Single
open Double (bitA join)
noncomputable section

variable {a b n m d k : ℕ} (p : Plan a b n m) (c : Weft.Play n m)
    {T : Rect d k} {δ : ℝ}

def grid (v : p.Valid c) : Grid (Fin a) (Fin b) :=
  ⟨p.rA,p.cB,p.repA,p.repB,v.repA_ok,v.repB_ok⟩

def covers (p : Plan a b n m) (r : Mask (Fin a) (Fin b)) (i : Fin n) (j : Fin m) : Prop :=
  r (p.pass i j).1 (p.y j).1 ∧ (p.pass i j = p.x i ∨
    r (p.x i).1 (p.y (p.tag0 i)).1 ∧ r (p.pass i j).1 (p.y (p.tag0 i)).1 ∧
    r (p.x i).1 (p.y (p.tag1 i)).1 ∧ r (p.pass i j).1 (p.y (p.tag1 i)).1)

instance (r : Mask (Fin a) (Fin b)) [∀ i j, Decidable (r i j)] (i : Fin n) (j : Fin m) :
    Decidable (covers p r i j) := by unfold covers; infer_instance

variable {p c} {r : Mask (Fin a) (Fin b)}
  {P : SlotA a → Meter I d} {Q : SlotB b → Meter I k} {v : p.Valid c}
  (s : Errors ((grid p c v).pass r) (p.board c) P Q T δ)

include s in
theorem read_bit {u : SlotA a} {w : SlotB b} {i : Fin n} {j : Fin m}
    (hm : r u.1 w.1) (h : p.compat u w) (hu : p.left u = some i) (hw : p.right w = some j)
    (f g : I → Bool) (hf : ∀ a b, c.check i j a b = true → f a = g b) (b : Bool) :
    Square.Close (283/200*δ) (((P u).post f).P b * T) (T * ((Q w).post g).P b) := by
  have m (x y : Bool) (e : x ≠ y) :
      size (((P u).post f).P x * T * ((Q w).post g).P y) ≤ δ := by
    apply s.hit u w ⟨hm,h⟩ f g x y
    intro a t ha ht
    apply Bool.eq_false_iff.mpr
    intro ok
    simp only [Plan.board, hu, hw] at ok
    exact e (ha.symm.trans ((hf a t ok).trans ht))
  exact paired _ _ _ _ s.pos (m b (!b) (by cases b <;> decide)) (m (!b) b (by cases b <;> decide))

include s in
theorem correct (i : Fin n) (j : Fin m) (hj : j ∈ c.choices i) (u : I)
    (extra : covers p r i j) :
    Square.Close (283/50*δ) (((P (p.x i)).post id).P u * T)
      (((P (p.pass i j)).post id).P u * T) := by
  by_cases eq : p.pass i j = p.x i
  · rw [eq]
    exact (Square.Close.refl _).mono (by linarith only [s.pos])
  obtain ⟨hu,_,h⟩ := v.all i j hj
  obtain ⟨c0m,c0u,c1m,c1u,f0,f1⟩ := h.resolve_left eq
  obtain ⟨e0m,e0u,e1m,e1u⟩ := extra.2.resolve_left eq
  have m0 := read_bit s e0m c0m (v.first i) (v.last (p.tag0 i)) (bitA 0) (bitA 0) f0 (bitA 0 u)
  have m1 := read_bit s e1m c1m (v.first i) (v.last (p.tag1 i)) (bitA 1) (bitA 0) f1 (bitA 1 u)
  have u0 := read_bit s e0u c0u hu (v.last (p.tag0 i)) (bitA 0) (bitA 0) f0 (bitA 0 u)
  have u1 := read_bit s e1u c1u hu (v.last (p.tag1 i)) (bitA 1) (bitA 0) f1 (bitA 1 u)
  have jm := join (Meter.proj _ _) (Meter.proj _ _) m0 m1
  have ju := join (Meter.proj _ _) (Meter.proj _ _) u0 u1
  rw [Delivered.pair_id] at jm ju
  exact (jm.trans ju.symm).mono (by linarith)

def payload (extra : ∀ i j, j ∈ c.choices i → covers p r i j) :
    Weft.Trial c T (214*δ) where
  P i := (P (p.x i)).obs id
  Q j := (Q (p.y j)).obs id
  pos := mul_nonneg (by norm_num) s.pos
  test i j hj u w bad := by
    obtain ⟨hu,hc,_⟩ := v.all i j hj
    have h := s.hit _ _ ⟨(extra i j hj).1,hc⟩ id id u w (by
      intro x y h1 h2
      change x = u at h1
      change y = w at h2
      simp [Plan.board,hu,v.last,h1,h2,bad])
    have f := ((correct s i j hj u (extra i j hj)).rproj (((Q (p.y j)).post id).proj w)).bound
    apply (mul_le_mul_of_nonneg_left f (by norm_num : (0 : ℝ) ≤ 32)).trans
    linarith only [h,s.pos]

def price (r b : ℕ) := r + (b+29)
def loss (r b w : ℕ) := price r b * 2 + w

theorem bound [NeZero a] [NeZero b] {r z w : ℕ}
    (hw : a*b ≤ 2^w) (v : p.Valid c)
    (f : Weft.Forces c z) (h : ¬ Witness (tiny r)) :
    (p.cgame c).qValue ≤ 1 - tiny (loss r z w) := by
  change (p.cgame c).toGame.qValue ≤ _
  rw [← (p.labels c).q_eq]
  apply (p.played c).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : Fin a → Meter Reply d := fun x => ⟨P x,hp x⟩
  let Q' : Fin b → Meter Reply k := fun y => ⟨Q y,hq y⟩
  have hm := miss_bound (p:=p) (c:=c) (r:=price r z) (w:=w) (NeZero.pos a)
    (NeZero.pos b) hw S.corr_isProb (sub_le_comm.mp e.le)
  obtain ⟨T',P'',Q'',hn,he⟩ := first_layer (grid p c v) (p.board c) (fun _ => id)
    (fun _ => id) (G:=p.played c) (fun _ _ _ _ => rfl) S.corr_isProb
    (r:=price r z) (w:=w) (by unfold price; omega) hm P' Q' hr ht
  apply h
  have all : ∀ i j, j ∈ c.choices i → covers p full i j :=
    fun _ _ _ => ⟨trivial,Or.inr ⟨trivial,trivial,trivial,trivial⟩⟩
  apply f (payload he all) hn
  rw [← mul_assoc]
  apply le_trans _ (show 2^16*tiny (price r z) ≤ tiny (r+(z+13)) from
    tiny_mul (by unfold price; omega))
  exact mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le

theorem upgrade [NeZero a] [NeZero b] {r z w b₀ : ℕ}
    (old : Result (p.cgame c) a b b₀) (hw : a*b ≤ 2^w) (v : p.Valid c)
    (f : Weft.Forces c z) (h : ¬ Witness (tiny r)) :
    Result (p.cgame c) a b (loss r z w) := by
  have q := bound hw v f h
  exact ⟨old.valid,old.nX,old.nY,old.nA,old.nB,old.weights,old.co,q,
    q.trans_lt (sub_lt_self _ (tiny_pos _))⟩

#print axioms correct
#print axioms payload
#print axioms upgrade
end
end MIPStar.Connes.Phase3Gap
