import Connes.Dinur.BridgeJoin.Side
import Connes.Dinur.BridgeLift.Factor

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Each participant uses a single dilation of every factor. The body
of this construction depends on the spectral lift only via its Gram
and variation properties. -/
variable {F K L R X A I ι : Type} [Fintype K] [Fintype L]
  [Fintype A] [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]

structure Model (S : Side F K L R X A I ι) where
  n : ℕ
  V : F → K → Matrix (Fin n) ι ℂ
  U : F → K → X → L → Matrix (Fin n) ι ℂ
  P : F → K → X → L → R → Projectors A (Fin n)
  gramV : ∀ f k, gram (V f k) = S.mean f k
  gramU : ∀ f k x l, gram (U f k x l) = S.cond f k x l
  change : ∀ f k x, mix (S.seed f) (fun l => gram (U f k x l - V f k)) ≤
    S.coeff x • (1 - S.mean f k)
  refine : ∀ f k x l r a, (U f k x l)ᴴ * (P f k x l r).E a * U f k x l = S.part f k x l r a

omit [Fintype ι] [DecidableEq ι] in
theorem gram_comp {T J : Type} [Fintype T] [Fintype J] [DecidableEq T]
    {W : Matrix J T ℂ} (h : Wᴴ * W = 1) (V : Matrix T ι ℂ) :
    gram (W * V) = gram V := by
  rw [gram, gram, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, h, Matrix.one_mul]

theorem realize [Nonempty A] (S : Side F K L R X A I ι) (G : Lift S.effects) :
    Nonempty (Model S) := by
  classical
  obtain ⟨D⟩ := BridgePVM.dilation A ι (Fin G.n × ι)
  let V := fun f k => G.V (.inl (f,k))
  let U := fun f k x l => G.V (.inr (f,k,x,l))
  have refines (f : F) (k : K) (x : X) (l : L) (r : R) :=
    D.refine (U f k x l) (S.part f k x l r) (S.part_nn f k x l r)
      ((S.part_sum f k x l r).trans (G.exact_gram (.inr (f,k,x,l))).symm)
  choose P hP using refines
  refine ⟨⟨D.n, fun f k => D.W * V f k, fun f k x l => D.W * U f k x l, P,
    ?_, ?_, ?_, hP⟩⟩
  · intro f k
    rw [gram_comp D.iso]
    exact G.exact_gram (.inl (f,k))
  · intro f k x l
    rw [gram_comp D.iso]
    exact G.exact_gram (.inr (f,k,x,l))
  · intro f k x
    simp only [← Matrix.mul_sub, gram_comp D.iso]
    exact G.shift (.inl (f,k)) (fun l => .inr (f,k,x,l)) (S.seed f) (S.coeff x)
      (S.design f x).pos ((S.design f x).nn.trans (S.bound f x)) (S.covariance f k x)

theorem model [Fintype F] [Fintype X] [Nonempty X] [Nonempty A]
    (S : Side F K L R X A I ι) : Nonempty (Model S) := by
  obtain ⟨G⟩ := BridgeLift.factor S.effects S.effects_nn S.effects_le
  exact realize S G

#print axioms realize
#print axioms model
end MIPStar.Connes.Dinur.BridgeJoin
