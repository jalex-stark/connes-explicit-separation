import Connes.GapFormal.CoherentFold

/-! Dinur/paper/costcoherent.tex eq:coherent, with the improved
product factor from costpacked.tex. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι) (X : Op ι)

variable [DecidableEq κ] {Y : Matrix κ ι ℂ}

omit [DecidableEq ι] [DecidableEq κ] in
/-- Bound the Hilbert–Schmidt pairing by the product of norms (eq:coherent). -/
lemma dot_bound (X Y : Matrix κ ι ℂ) : dot X Y ≤ √(sqF X)*√(sqF Y) := by
  rw [← sqrt_mul (sqF_nn _)]
  exact le_sqrt_of_sq_le (cs X Y)

omit [DecidableEq P] in
/-- Separate the fine diagonal contribution from the two-factor error pairing (eq:coherent). -/
theorem split_coarse (p : Polar Y) (l : P → A) (R : A → Op ι) (hr : ∀ a, Orth (R a))
    (D : Projectors A κ) :
    ∑ a, sqF (D.E a*Y*(coarse C l).E a*R a) ≤
    (∑ i, sqF (Y*C.E i*R (l i)))+
    ∑ a, dot (p.first (D.E a)) (second p.X C p.pos l R a) := by
  refine le_trans ?_ (add_le_add_left (diagonal_bound C l Y R hr D) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [project_norm _ (orth _ _) (hr a),second,← p.pairing (orth D a)]
  simp only [tile,off,Matrix.mul_sub,Matrix.sub_mul,tr_sub]
  exact le_of_eq (by ring)

/-- Bound the coherent remainder by twice the square root of the joint collision price
(eq:coherent). -/
theorem coherent_remainder (p : Polar Y) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (e : Rare μ f R δ) (D : Z × H → Projectors (A × B) κ) :
    (μ.product ν).E (fun z => ∑ a : A × B,
      dot (p.first ((D z).E a))
        (second p.X C p.pos (jointLabel f g z) (fun a => R z.1 a.1) a)) ≤
      2*√(χ*δ)*sqF Y := by
  have h₁ := (μ.product ν).mono fun z => p.full_cost (D z)
  rw [Draw.const] at h₁
  have h₂ := second_mean C p.X p.pos hf hg hd hc hr e
  rw [p.square] at h₂
  refine le_trans ((μ.product ν).stack_cs
    (fun z a => sqF_nn _) (fun z a => sqF_nn _) (fun z a => dot_bound _ _)) ?_
  refine (mul_le_mul (sqrt_le_sqrt h₁) (sqrt_le_sqrt h₂) (sqrt_nonneg _) (sqrt_nonneg _)).trans ?_
  rw [sqrt_mul (by positivity : 0 ≤ 4*(χ*δ)),sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show √4 = 2 by norm_num]
  have hh := sq_sqrt (sqF_nn Y)
  exact le_of_eq (by linear_combination 2*√(χ*δ)*hh)

/-- The full PVM can depend on both public indices and on additional fixed inputs. There is no
joint measurability requirement across them (eq:coherent). -/
theorem coherent (Y : Matrix κ ι ℂ) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (e : Rare μ f R δ) (D : Z × H → Projectors (A × B) κ) :
    (μ.product ν).E (fun z => ∑ a : A × B,
      sqF ((D z).E a*Y*(coarse C (jointLabel f g z)).E a*R z.1 a.1)) ≤
      μ.E (fun z => ∑ i, sqF (Y*C.E i*R z (f z i)))+2*√(χ*δ)*sqF Y := by
  have h := (μ.product ν).mono fun z => split_coarse C (polar Y) (jointLabel f g z)
    (fun a => R z.1 a.1) (fun a => hr z.1 a.1) (D z)
  rw [Draw.add] at h
  refine h.trans (add_le_add ?_ (coherent_remainder C (polar Y) hf hg hd hc hr e D))
  rw [Draw.product_E]
  simp only [jointLabel,Draw.const,le_refl]

#print axioms split_coarse
#print axioms coherent_remainder
#print axioms coherent
end MIPStar.GapFormal.HS
