import Connes.Phase3Small.DriftCuts

/-! Both orders of a moved row, with right answers grouped by
the rejected sign. The commutator budget is paid once per row. -/
namespace MIPStar.Connes.Phase3Small.Drift
open Square Matrix Finset Weft AltPort Phase3Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Coast.Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Tide.Ready (w:=w) r s u c)
    (valid : u.Valid c)

def mask (V : I → I → Bool) (i : J) (p : Bool) := ban V (fun a => sign a i) p

theorem mask_true (V : I → I → Bool) (i : J) {a b : I} (e : V a b = false) :
    mask V i (sign a i) b = true := decide_eq_true ⟨a,rfl,e⟩

theorem same {x : Fin n} {y : Fin m} (o : c.row x = none)
    {a b z : I} (e : c.check x y z b = false) (v : sign a (c.color y) = sign z (c.color y)) :
    c.check x y a b = false := by
  simp only [Board.check,o,v] at e ⊢
  exact e

include h in
theorem bundle {x : Fin n} {y : Fin m} (o : c.row x = none) {f : Face l}
    (p : f.Match c x (u.origin f.index)) (q : c.color y = f.axis)
    (v : Tide.reliable (w:=w) r s u c f.index = true) (b : Bool) :
    size (part (Tide.left D f.index) f.axis b*T*
      (Tide.right D (Fin.castAdd t y)).pick (mask (c.check x y) f.axis b))^2 ≤ (26000*δ)^2 := by
  let g := mask (c.check x y) f.axis b
  by_cases ex : ∃ j, g j = true
  · obtain ⟨j,e⟩ := ex
    obtain ⟨a,ha,_⟩ := of_decide_eq_true e
    have g' (i : I) (u' : g i = true) : c.check x y a i = false := by
      obtain ⟨z,hz,e'⟩ := of_decide_eq_true u'
      exact same o e' (by rw [q]; exact ha.trans hz.symm)
    have t := Tide.shift D h x y a g g' e o p q v
    unfold readBit at t
    change sign a f.axis = b at ha
    rw [ha] at t
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) t 2
  · have ef : ∀ j, mask (c.check x y) f.axis b j = false :=
      fun j => Bool.eq_false_iff.mpr (fun h' => ex ⟨j,h'⟩)
    simp only [Obs.pick,Obs.eval,ef,bit,Bool.false_eq_true,if_false,zero_smul,sum_const_zero,
      Matrix.mul_zero,size,rectHSNorm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact sq_nonneg _

theorem side {i j : J} {P R : Obs d} {Q : Obs k}
    (V : I → I → Bool) (e : i ≠ j)
    (hs : ∀ b a a', V a b = false → V a' b = false → sign a i = sign a' i)
    (hit : ∀ p, size (part P i p*T*Q.pick (mask V i p))^2 ≤ (26000*δ)^2)
    (w : size (comm P R i j T)^2 ≤ (55000*δ)^2) :
    (∑ a, ∑ b, if V a b then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T (Q.P b)) ≤
      (87000*δ)^2 := by
  let X := comm P R i j T
  let A := fun p => part P i p*T*Q.pick (mask V i p)
  let Z := fun b => ∑ p, size (A p*Q.P b)^2
  have hz : (∑ b, Z b) ≤ 2*(26000*δ)^2 := by
    unfold Z
    rw [sum_comm]
    simp_rw [← Energy.cols]
    exact (sum_le_sum (s:=univ) fun p _ => hit p).trans (by simp)
  have col (b : I) :
      6*(∑ a, if V a b then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T (Q.P b))
        ≤ 15*Z b + 8*size (X * Q.P b)^2 := by
    refine cost_column (P:=P) (T:=T) e (Q.P b) (fun a => V a b) (hs b)
      (sum_nonneg fun p _ => sq_nonneg _) ?_ R
    intro a ha
    refine le_trans ?_ (single_le_sum (f:=fun p => size (A p*Q.P b)^2)
      (fun _ _ => sq_nonneg _) (mem_univ (sign a i)))
    unfold A
    dsimp only
    rw [Matrix.mul_assoc _ (Q.pick _),Obs.pick,Q.at_right,mask_true V i ha]
    simp [bit]
  have total := sum_le_sum (s:=univ) fun b _ => col b
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Energy.cols Q X] at total
  change size X^2 ≤ _ at w
  rw [sum_comm]
  linarith only [total,hz,w,sq_nonneg δ]

#print axioms bundle
#print axioms side
end
end MIPStar.Connes.Phase3Small.Drift
