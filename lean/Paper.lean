/-
Root library module for the strict, concrete Lean 4 formalization of
*Classical Sampling of Shallow Two-Dimensional Random Circuits with Weak Final-Layer Noise*
(`paper/main.tex` and `paper/SM.tex`).

Run `lake env python3 verify_paper.py` to rebuild both libraries, check statement
regressions and replay the project declarations. See Paper/README.md for scope.
-/
import Paper.VacuityAudit
import Paper.HaarMeasure
import Paper.Circuit
import Paper.LightCone
import Paper.Sampler
import Paper.ChannelsConcrete
import Paper.SphereAxis
import Paper.SingleSiteConcrete
import Paper.FixedInterfaces
import Paper.CoarseGrid
import Paper.LocalGeometry
import Paper.SwapScheduleConcrete
import Paper.CircuitDisintegration
import Paper.LocalEstimateConcrete
import Paper.MainTheorems
import Paper.AdaptiveWindow
import Paper.FixedCount
import Paper.FinitePrecision
import Paper.Strip
import Paper.GatePrecision
import Paper.IntegerQuery
import Paper.SeedSampler
import Paper.PrecisionBounds
import Paper.Consequences
import Paper.Readout
