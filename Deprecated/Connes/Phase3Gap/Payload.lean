import Connes.Phase3Gap.Payload
import Deprecated.Connes.Phase3Gap.Layer

/-! Declarations formerly in `Connes.Phase3Gap.Payload` that no main theorem uses. -/

/-! Recover a four-answer payload from a sparse single-square layout. The same
argument will serve when a further outer layer hides some comparisons. -/
namespace MIPStar.Connes.Phase3Gap
open Square Matrix AltPort Finset Mux Crown
open Tradeoff.Single
open Double (bitA join)
noncomputable section

variable {a b n m d k : ℕ} (p : Plan a b n m) (c : Weft.Play n m)
    {T : Rect d k} {δ : ℝ}

variable {p c} {r : Mask (Fin a) (Fin b)}
  {P : SlotA a → Meter I d} {Q : SlotB b → Meter I k} {v : p.Valid c}
  (s : Errors ((grid p c v).pass r) (p.board c) P Q T δ)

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

#print axioms upgrade
end
end MIPStar.Connes.Phase3Gap
