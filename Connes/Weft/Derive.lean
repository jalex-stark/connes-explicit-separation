module

public import Connes.Weft.Swap
public import Connes.TritKraus
public import Connes.Arch.Read

@[expose] public section
/-! Interpret the compressed strategy on the original board through
its Kraus operators. The projective dilation is applied only at the end. -/
namespace MIPStar.Connes.Weft
open Square Matrix Crown
open Trit (normalized)
open scoped ComplexOrder
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {T : Rect d k} {ε C : ℝ}

def operator (s : Layout n l t) (P : Fin l → Obs d) : Fin l ⊕ Fin t → I → M d :=
  Sum.elim (fun x => (P x).P) (fun i => step (s.moved i) P)

theorem operator_sum (g : s.Valid c) (P : Fin l → Obs d) (x : Fin l ⊕ Fin t) :
    ∑ a, (operator s P x a)ᴴ * operator s P x a = 1 := by
  cases x with
  | inl x =>
    simp only [operator,Sum.elim_inl,(P x).ok.adj,(P x).ok.idem,(P x).ok.total]
  | inr i => exact sequential _ _ (g.rows i).2.1

theorem transpose_sum (Q : Obs k) : ∑ b, (Q.P b)ᵀᴴ * (Q.P b)ᵀ = 1 := by
  have adj (b : I) : (Q.P b)ᵀᴴ = (Q.P b)ᵀ := by
    change ((Q.P b)ᴴ)ᵀ = _
    rw [Q.ok.adj]
  simp only [adj,← transpose_mul,Q.ok.idem,← Matrix.transpose_sum,Q.ok.total,transpose_one]

def measurement (A : I → M d) (h : ∑ a, (A a)ᴴ * A a = 1) : POVM I (Fin d) where
  E a := (A a)ᴴ * A a
  posSemidef _ := Matrix.posSemidef_conjTranspose_mul_self _
  sum_eq_one := h

def strategy (g : s.Valid c) (u : Trial (s.board c) T ε) (ht : size T = 1) :
    QStrategy (Fin n) (Fin m) I I (Fin d) (Fin k) where
  ψ := Trit.vec T
  norm_ψ := normalized ht
  alice x := measurement _ (operator_sum g u.P (s.restore x))
  bob y := measurement _ (transpose_sum (u.Q (Fin.castAdd t y)))

theorem applied (g : s.Valid c) (u : Trial (s.board c) T ε)
    (x : Fin l ⊕ Fin t) {y : Fin m} (h : y ∈ c.choices (s.source x))
    {a b : I} (w : c.check (s.source x) y a b = false) :
    size (operator s u.P x a * T * (u.Q (Fin.castAdd t y)).P b) ≤ 2*ε := by
  cases x with
  | inl x =>
    have e := u.test _ _ (s.known c x y h) a b ((s.compare c x y h a b).trans w)
    change size ((u.P x).P a * T * (u.Q (Fin.castAdd t y)).P b) ≤ _
    linarith only [u.pos,e]
  | inr i => exact step_loss g u i w

theorem event (g : s.Valid c) (u : Trial (s.board c) T ε)
    (ht : size T = 1) (x : Fin n) (y : Fin m) (h : y ∈ c.choices x)
    (a b : I) (w : c.check x y a b = false) :
    (strategy g u ht).corr x y a b ≤ (2*ε)^2 := by
  have e := Dilate.rect_probability (operator s u.P (s.restore x) a)
    ((u.Q (Fin.castAdd t y)).P b)ᵀ (Trit.vec T)
  rw [transpose_transpose,show Dilate.rect (Trit.vec T) = T from rfl] at e
  refine e.symm.le.trans (pow_le_pow_left₀ (ThomGame.Analysis.rectHSNorm_nonneg _ _) ?_ _)
  exact applied g u _ (by rw [g.covers]; exact h) (by rw [g.covers]; exact w)

theorem restore (g : s.Valid c) (u : Trial (s.board c) T ε) (ht : size T = 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Square.Trial c Y (2^6*ε)) := by
  obtain ⟨D,K,_,_,Y,P,Q,e,hp,hq,r⟩ := Dilate.rectangular (strategy g u ht)
  have p := u.pos
  refine ⟨D,K,Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y h i j z
  have v : size (P x i*Y*Q y j) ≤ 2*ε := by
    apply (sq_le_sq₀ (ThomGame.Analysis.rectHSNorm_nonneg _ _) (by positivity)).mp
    exact (r x y i j).le.trans (event g u ht _ _ h _ _ z)
  exact (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 32)).trans (by linarith)

theorem forces_of_reading (g : s.Valid c) {b : ℕ} (p : Arch.Reading c C) (h : C ≤ 2^b) :
    Forces (s.board c) (b+6) := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := restore g u ht
  apply Arch.read_at q p h w
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

#print axioms restore
#print axioms forces_of_reading
end
end MIPStar.Connes.Weft
