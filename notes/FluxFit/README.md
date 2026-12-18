# Paired bounds from SchurCut

Import `scratch.connes.FluxFit.Final`. Open `MIPStar.Connes.FluxFit`. As throughout this package `tiny n` is 2 to the power −n.

| Application | Paired exponent r | γ | α | Result with Residue and Cascade |
|---|---:|---:|---:|---|
| Four | 68 | 25·2⁻¹⁹ | 5475·2⁻²⁸ | Crown.Rigidity at 2⁻¹³¹ |
| Six | 65 | 27·2⁻¹⁵ | 7025·2⁻²⁵ | Weighted.Six.Inputs at 2⁻¹²⁸ and 2⁻¹⁵ imply False |
| Witness | 65 | 27·2⁻¹⁵ | 7025·2⁻²⁵ | No Crown.Witness at 2⁻²³² |

`pairedFour g q s h k hd hb hz` and `pairedSix g q s h k hd hb hz` expose matching independently of the thermal conversion. Here g is the original input, q and s are paired estimates for H and G at 2⁻ʳ, h and k are readiness estimates at β for H and G of the padded tuple, hd gives 128 δ ≤ β, hb gives β ≤ 2⁻ʳ, and hz bounds δ for Four or η for Six by 2⁻¹⁵. The conclusions are the marked comparison at 1/2 and False respectively. The lower-level certificates `providesFour`, `providesSix`, `Four.good` and `Six.good` also remain available for use with SignWalk. The closed results are `rigid_fluxfit`, `refute_fluxfit` and `no_fluxfit`.

The schedules use η exponents 82 and 76, with widths in units of 2⁻¹⁸

* Four uses (3314,222,66,132,265,530,1060,2119).
* Six uses (1498,87,97,194,389,778,1555,3110).

The active energy test now costs one sixth the product of the coarea budgets. The reserved deficit uses the coefficient pair 15/8 and 8/5 from SchurCut. Matching uses the original RaceMatch profile with precision 12. Return comparison bounds are below 0.476 and 1.372 respectively. All inequalities are proved in Lean. `search.py` evaluates the chosen constants with exact rational arithmetic and `render.py` produces the proofs. No external arithmetic or numerical search is used in checking.

Run `scratch/connes/FluxFit/check.sh` at the repository root after SchurCut/cache and the Residue modules in p2cache are available. Run `python3 -B verify.py` here to validate the manifest, generated files, object freshness, diagnostics and recursive axiom reports.
