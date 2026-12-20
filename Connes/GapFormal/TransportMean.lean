import Connes.GapFormal.ConditionalMask

/-! Dinur/paper/costweighted.tex. Lift rules for expectations to
complex matrix averages without operator-valued conditioning axioms. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B]

variable (p : Draw A) (R : A → Op ι)

/-- Real part of an entry of a matrix mean (sec:weighted). -/
lemma m_re (i j : ι) : ((mix p.w R) i j).re = p.E (fun a => (R a i j).re) := by
  simp [mix,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Draw.E]

/-- Imaginary part of an entry of a matrix mean (sec:weighted). -/
lemma m_im (i j : ι) : ((mix p.w R) i j).im = p.E (fun a => (R a i j).im) := by
  simp [mix,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Draw.E]

/-- Average over a dependent draw by iterated matrix averages (sec:weighted). -/
lemma m_bind (q : A → Draw B) (T : B → Op ι) :
    mix (p.bind q).w T = mix p.w fun a => mix (q a).w T := by
  ext i j; apply Complex.ext
  · simp only [m_re,Draw.bind_E]
  · simp only [m_im,Draw.bind_E]

/-- Write a product expectation as two successive matrix averages (sec:weighted). -/
lemma m_product (q : Draw B) (T : A × B → Op ι) :
    mix (p.product q).w T = mix p.w fun a => mix q.w fun b => T (a,b) := by
  ext i j; apply Complex.ext
  · simp only [m_re,Draw.product_E]
  · simp only [m_im,Draw.product_E]

/-- Pull a matrix expectation back along a map (sec:weighted). -/
lemma m_map (f : A → B) (T : B → Op ι) :
    mix (p.map f).w T = mix p.w fun a => T (f a) := by
  ext i j; apply Complex.ext
  · simp only [m_re,Draw.map_E]
  · simp only [m_im,Draw.map_E]

variable [Nonempty B] [DecidableEq B] (z : A → B) (k : A → F) (r : Draw F)

/-- Recover a joint matrix mean from the conditional laws at each point (sec:weighted). -/
lemma m_cond (h : Lawful p z k r) (T : B → A → Op ι) :
    mix (Draw.uniform B).w (fun b => mix (givenAt p z k r h b).w (T b)) =
    mix p.w fun a => T (z a) a := by
  ext i j; apply Complex.ext
  · simp only [m_re]
    exact reconstruct p z k r h (fun b a => (T b a i j).re)
  · simp only [m_im]
    exact reconstruct p z k r h (fun b a => (T b a i j).im)

#print axioms m_product
#print axioms m_cond
end Channel
end MIPStar.GapFormal.ScalePrice
