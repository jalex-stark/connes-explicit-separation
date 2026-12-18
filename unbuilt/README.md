# Additional Lean source excerpts

The main and companion game theorems and all seven games in Appendix B
build from [Connes](../Connes). These seven extra files record related
statements for readers of Appendix A. They use module names and dependencies
from the original working development and are outside the Lake build.

* `AltInternality.lean.txt` and `Thom/{Universal,Filters,Main}.lean.txt` concern the
  structural internality and normalization results.
* `RootSOS/Audit.lean.txt` and `HeatTight.lean.txt` give auxiliary checks and bounds.
* `Clip57Counts.lean.txt` gives the separate tuple-count statement. The
  [game check](../Check.lean) evaluates the count directly.

These excerpts have no independent audit. The version at commit `a25633d`
also preserved earlier copies of 52 modules now represented in the build.
It retains a few side lemmas omitted from the reduced proofs.
