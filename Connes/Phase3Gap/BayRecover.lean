import Connes.Phase3Gap.BayTurn

/-! Reconstruct the full row by measuring its first sign, then the
representative of the omitted sign. Dilate the resulting measurements
only after bounding every losing event. -/
namespace MIPStar.Connes.Phase3Gap.Bay
open Square Matrix AltPort Weft
open Win (sign)
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {ε : ℝ}
  {c : Play n m} {s : Code n m} {x : Fin n} {z : Rule n m}
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

def observe (s : Code n m) (P : Fin n → Obs d) (x : Fin n) (a : I) :=
  match s x with
  | none => (P x).P a
  | some z => part (P z.row) z.bit (sign a z.snd) * part (P x) z.fst (sign a z.fst)

theorem complete (g : valid c s) (P : Fin n → Obs d) (x : Fin n) :
    ∑ a, (observe s P x a)ᴴ * observe s P x a = 1 := by
  cases e : s x with
  | none => simp only [observe,e,(P x).ok.adj,(P x).ok.idem,(P x).ok.total]
  | some z =>
    simp only [observe,e]
    have h := (fit c s g e).1
    let f : Bool × Bool → M d := fun r =>
      (part (P z.row) z.bit r.2 * part (P x) z.fst r.1)ᴴ *
        (part (P z.row) z.bit r.2 * part (P x) z.fst r.1)
    change ∑ a : I, f (twoBits h a) = 1
    rw [(twoBits h).sum_comp f,Fintype.sum_prod_type,← part_sum (P x) z.fst]
    apply Finset.sum_congr rfl
    intro v _
    have A : (part (P x) z.fst v)ᴴ = part (P x) z.fst v := (part_proj _ _ _).2
    have B (w : Bool) : (part (P z.row) z.bit w)ᴴ * part (P z.row) z.bit w =
        part (P z.row) z.bit w := by
      rw [show (part (P z.row) z.bit w)ᴴ = part (P z.row) z.bit w from (part_proj _ _ _).2]
      exact (part_proj _ _ _).1
    dsimp only [f]
    simp_rw [conjTranspose_mul,A,← Matrix.mul_assoc,
      Matrix.mul_assoc (part (P x) z.fst v) (part (P z.row) z.bit _)ᴴ (part (P z.row) z.bit _),B]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,part_sum,Matrix.mul_one]
    exact (part_proj _ _ _).1

theorem small_part {P : Obs d} {V : M k} {i : J} {p : Bool} (pos : 0 ≤ ε)
    (h : ∀ a, sign a i = p → 32*size (P.P a*T*V) ≤ ε) :
    size (part P i p*T*V) ≤ 2*ε/32 := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  have w := Phase3Weft.part_bound V h
  linarith only [w,sq_nonneg ε]

theorem applied (g : valid c s) (u : Weft.Trial (play c s) T ε)
    (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) (a b : I)
    (bad : c.check x y a b = false) :
    size (observe s u.P x a * T * (u.Q y).P b) ≤ 122*ε/32 := by
  cases e : s x with
  | none =>
    have z := u.test x y h a b (by simp only [play,e,bad])
    simp only [observe,e]
    linarith only [z,u.pos]
  | some z =>
    simp only [observe,e]
    by_cases w : y = z.right
    · subst y
      obtain ⟨_,_,_,f,_,r,q,_⟩ := fit c s g e
      have v : size (part (u.P z.row) z.bit (sign a z.snd) * T * (u.Q z.right).P b) ≤ 2*ε/32 := by
        apply small_part u.pos
        intro a' ha
        apply u.test _ _ f a' b
        apply Bool.eq_false_iff.mpr
        intro j
        rw [q,← ha,r a' b j] at bad
        simp at bad
      have u' := restrict_factor v (part_proj (u.P x) z.fst (sign a z.fst))
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at u'
      have w : Square.Close (120*ε/32)
          (part (u.P z.row) z.bit (sign a z.snd) * part (u.P x) z.fst (sign a z.fst) * T)
          (part (u.P x) z.fst (sign a z.fst) * part (u.P z.row) z.bit (sign a z.snd) * T) := by
        change size (Phase3Weft.delta _ _ _) ≤ _
        rw [Phase3Weft.same_left,Phase3Weft.same_right]
        exact turn g u e
      have t := (w.rproj ((u.Q z.right).proj b)).bound
      exact t.trans (by linarith only [u'])
    · have v : size (part (u.P x) z.fst (sign a z.fst) * T * (u.Q y).P b) ≤ 2*ε/32 := by
        apply small_part u.pos
        intro a' ha
        apply u.test _ _ h a' b
        have j := outside c s g e h w b ha
        simp [play,e,h,w,j,bad]
      have v' := restrict_factor v (part_proj (u.P z.row) z.bit (sign a z.snd))
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at v'
      exact v'.trans (by linarith only [u.pos])

def strategy (g : valid c s) (u : Weft.Trial (play c s) T ε) (ht : size T = 1) :
    QStrategy (Fin n) (Fin m) I I (Fin d) (Fin k) where
  ψ := Trit.vec T
  norm_ψ := Trit.normalized ht
  alice x := measurement _ (complete g u.P x)
  bob y := measurement _ (transpose_sum (u.Q y))

theorem event (g : valid c s) (u : Weft.Trial (play c s) T ε) (ht : size T = 1)
    (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) (a b : I) (w : c.check x y a b = false) :
    (strategy g u ht).corr x y a b ≤ (122*ε/32)^2 := by
  have e := Dilate.rect_probability (observe s u.P x a) ((u.Q y).P b)ᵀ (Trit.vec T)
  rw [transpose_transpose,show Dilate.rect (Trit.vec T) = T from rfl] at e
  refine e.symm.le.trans (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) ?_ _)
  exact applied g u x y h a b w

theorem recover (g : valid c s) (u : Weft.Trial (play c s) T ε) (ht : size T = 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Weft.Trial c Y (122*ε)) := by
  obtain ⟨D,K,_,_,Y,P,Q,e,hp,hq,r⟩ := Dilate.rectangular (strategy g u ht)
  have p := u.pos
  refine ⟨D,K,Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y h i j z
  have v : size (P x i*Y*Q y j) ≤ 122*ε/32 := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    exact (r x y i j).le.trans (event g u ht _ _ h _ _ z)
  change 32*size (P x i*Y*Q y j) ≤ 122*ε
  linarith only [v]

open Crown in
theorem forces {b : ℕ} (g : valid c s) (f : Point.Forces c b) : Point.Forces (play c s) (b+7) := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := recover g u ht
  apply f q w
  have v : 2^7*tiny (r+(b+7)) ≤ tiny (r+b) := tiny_mul (by omega)
  linarith only [he,v,u.pos]

#print axioms applied
#print axioms recover
#print axioms forces
end
end MIPStar.Connes.Phase3Gap.Bay
