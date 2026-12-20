import Connes.Dinur.BridgeJoin.Unit

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Push any Boolean test through the exact answer law. The order of
summation in the result is play first, then the conditional seed pair. -/

section
variable {A B T : Type} [Fintype A] [Fintype B] [Fintype T]

theorem mass_sum (f : T → A → B → ℝ) (test : A → B → Bool) :
    mass (fun a b => ∑ t, f t a b) test = ∑ t, mass (f t) test := by
  unfold mass
  rw [sum_comm (f := fun t a => ∑ b, if test a b then f t a b else 0)]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  split <;> simp_all

theorem mass_mul (r : ℝ) (f : A → B → ℝ) (test : A → B → Bool) :
    mass (fun a b => r * f a b) test = r * mass f test := by
  simp only [mass,Finset.mul_sum,mul_ite,mul_zero]

theorem mass_atom [DecidableEq A] [DecidableEq B] (P : Prop) [Decidable P]
    (u : A) (v : B) (h : ℝ) (test : A → B → Bool) :
    mass (fun a b => if P ∧ u = a ∧ v = b then h else 0) test =
      if P then h * (if test u v then 1 else 0) else 0 := by
  by_cases hp : P
  · unfold mass
    rw [sum_eq_single u]
    · rw [sum_eq_single v]
      · simp [hp]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  · simp [mass,hp]

end

variable {F K L R X Y A B I J O P ι κ : Type}
  [Fintype F] [Fintype K] [DecidableEq K] [Fintype L] [Fintype R]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype O] [Fintype P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (μ : Law F) (H : Scheme F L X I) (G : Scheme F R Y J)
  (r : Readout F K L R X A I O) (s : Readout F K R L Y B J P)
  (D : Local I O ι) (E : Local J P κ) (v : ι × κ → ℂ)
variable (α : F → X → I → L → ℝ) (β : F → Y → J → R → ℝ)

def kernel (x : X) (y : Y) (test : A → B → Bool)
    (f : F) (i : I) (j : J) (o : O) (p : P) :=
  ∑ l, α f x i l * ∑ u, β f y j u *
    (if test (r.get f l u x i o) (s.get f u l y j p) then (1 : ℝ) else 0)

omit [Fintype K] in
theorem fresh_test (h : I → J → O → P → ℝ) (x : X) (y : Y) (test : A → B → Bool) :
    mass (fresh μ H G r s α β h x y) test =
      ∑ f, μ.w f * ∑ i, H.base f i * ∑ j, G.base f j *
      ∑ o, ∑ p, h i j o p * (if r.tag f i o = s.tag f j p then
        kernel r s α β x y test f i j o p else 0) := by
  unfold fresh
  simp only [mass_sum, mass_mul, mass_atom]
  refine sum_congr rfl fun f _ => congrArg (μ.w f * ·) ?_
  refine sum_congr rfl fun i _ => congrArg (H.base f i * ·) ?_
  refine sum_congr rfl fun j _ => congrArg (G.base f j * ·) ?_
  simp only [Finset.mul_sum]
  rw [reverse_four]
  refine sum_congr rfl fun o _ => sum_congr rfl fun p _ => ?_
  by_cases ht : r.tag f i o = s.tag f j p
  · simp only [if_pos ht,kernel, Finset.mul_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun u _ => ?_
    ring
  · simp [ht]

#print axioms fresh_test
end MIPStar.Connes.Dinur.BridgeJoin
