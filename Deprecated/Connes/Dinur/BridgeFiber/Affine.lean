import Connes.Dinur.BridgeFiber.Affine
import Deprecated.Connes.Dinur.BridgeFiber.Uniform

/-! Declarations formerly in `Connes.Dinur.BridgeFiber.Affine` that no main theorem uses. -/

/-!
The affine sampler of §3. H may be singular. Every draw is a full-rank map
on ker H together with an unrestricted shift. The same law on these draws
works simultaneously for every surjective prefix projection and prefix value.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.Bridge
open Finset
open scoped MatrixOrder

variable {K V Y W Z : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] [Fintype V] [DecidableEq Y] [DecidableEq Z]

variable [Fintype Z]

theorem affine_variance [DecidableEq V] (H : V →ₗ[K] Y) (x : V) (C : W →ₗ[K] Z)
    (onto : Function.Surjective C) (b : Z) [Fintype (Coins H W)] [Nonempty (Coins H W)]
    (large : 1 < (fiber H x).card) {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : V → Op ι) (pos : ∀ i, 0 ≤ E i) (le : ∀ i, E i ≤ 1) :
    (∑ o : Coins H W, fair (Coins H W) o •
      ((mix (uniformOn (prefixSet H x C b o)) E - mix (uniformOn (fiber H x)) E) *
       (mix (uniformOn (prefixSet H x C b o)) E - mix (uniformOn (fiber H x)) E))) ≤
    (((Fintype.card Z : ℝ) - 1) / ((fiber H x).card - 1 : ℝ)) •
      (mix (uniformOn (fiber H x)) E -
        mix (uniformOn (fiber H x)) E * mix (uniformOn (fiber H x)) E) :=
  variance (design_affine H x C onto b large) E pos le

#print axioms affine_variance

end MIPStar.Connes.Dinur.BridgeFiber
