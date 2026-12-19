import Connes.Phase3Gap.ForkColumn
import Connes.Phase3Gap.ForkTurn
import Connes.Phase3Gap.BayRecover

/-! For each retained row average the two orders of the two binary
measurements. An entire losing column is charged only once. -/
namespace MIPStar.Connes.Phase3Gap.Fork
open Square Matrix AltPort Finset Weft Phase3Weft Bay
open Win (sign)
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {ε : ℝ}
  {c : Play n m} {s : Bay.Code n m} {x : Fin n} {z : Bay.Rule n m}
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

def other (s : Bay.Code n m) (P : Fin n → Obs d) (x : Fin n) (a : I) :=
  match s x with
  | none => (P x).P a
  | some z => part (P x) z.fst (sign a z.fst) * part (P z.row) z.bit (sign a z.snd)

theorem full (g : valid c s) (P : Fin n → Obs d) (x : Fin n) :
    ∑ a, (other s P x a)ᴴ * other s P x a = 1 := by
  cases e : s x with
  | none => simp only [other,e,(P x).ok.adj,(P x).ok.idem,(P x).ok.total]
  | some z =>
    simp only [other,e]
    exact total _ _ _ _ (fit c s g e).1.symm

def prob (s : Bay.Code n m) (P : Fin n → Obs d) (x : Fin n) (a : I) (T : Rect d k) (V : M k) :=
  (size (observe s P x a*T*V)^2 + size (other s P x a*T*V)^2)/2

theorem price (g : valid c s) (u : Weft.Trial (play c s) T ε) (e : s x = some z)
    (y : Fin m) (h : y ∈ c.choices x) (b : I) :
    6*(∑ a : I, if c.check x y a b then 0 else prob s u.P x a T ((u.Q y).P b)) ≤
      30*(ε/32)^2 + 8*size (comm (u.P x) (u.P z.row) z.fst z.bit T * (u.Q y).P b)^2 := by
  obtain ⟨ne,_,_,f,_,r,q,_⟩ := fit c s g e
  have eq (a : I) (V : M k) : prob s u.P x a T V =
      blend (part (u.P x) z.fst (sign a z.fst)) (part (u.P z.row) z.bit (sign a z.snd)) T V := by
    simp only [prob,observe,other,e,blend]
  simp_rw [eq]
  by_cases w : y = z.right
  · subst y
    have rev : comm (u.P x) (u.P z.row) z.fst z.bit T =
        -comm (u.P z.row) (u.P x) z.bit z.fst T := by
      simp only [Phase3Weft.comm,Phase3Weft.delta,neg_sub]
    rw [rev,Matrix.neg_mul,size_neg]
    simp_rw [blend_comm (part (u.P x) _ _) (part (u.P z.row) _ _)]
    refine budget z.bit z.fst ne.symm _ (fun a => c.check x z.right a b) ?_ ?_ (u.P x)
    · intro a d h
      simp only [q,h]
    · intro a bad
      apply part_bound
      intro a' ha
      apply u.test _ _ f a' b
      apply Bool.eq_false_iff.mpr
      intro j
      change c.check x z.right a b = false at bad
      rw [q,← ha,r a' b j] at bad
      simp at bad
  · refine budget z.fst z.bit ne _ (fun a => c.check x y a b) ?_ ?_ (u.P z.row)
    · exact fun _ _ ha => outside _ _ g e h w b ha
    · intro a bad
      apply part_bound
      intro a' ha
      apply u.test _ _ h a' b
      have j := outside c s g e h w b ha
      simp [play,e,h,w,j,bad]

theorem bound (g : valid c s) (u : Weft.Trial (play c s) T ε)
    (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) :
    (∑ a : I, ∑ b : I, if c.check x y a b then 0 else prob s u.P x a T ((u.Q y).P b)) ≤
        (37*ε/32)^2 := by
  cases e : s x with
  | none =>
    apply le_trans (b:=∑ _a : I, ∑ _b : I, (ε/32)^2)
    · refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split
      · exact sq_nonneg _
      · rename_i bad
        have v := u.test _ _ h a b (by simp [play,e,bad])
        let z := size ((u.P x).P a*T*(u.Q y).P b)
        have he : z ≤ ε/32 := by unfold z; linarith only [v]
        simp only [prob,observe,other,e]
        change (z^2+z^2)/2 ≤ _
        rw [show (z^2+z^2)/2 = z^2 by ring]
        exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) he 2
    · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg ε]
  | some z =>
    let X := comm (u.P x) (u.P z.row) z.fst z.bit T
    have a := sum_le_sum (s:=univ) fun b _ => price g u e y h b
    rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,← Energy.cols (u.Q y) X] at a
    have p := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (Fork.turn g u e) 2
    change size X^2 ≤ _ at p
    rw [sum_comm]
    linarith only [a,p,sq_nonneg ε]

#print axioms price
#print axioms bound
end
end MIPStar.Connes.Phase3Gap.Fork
