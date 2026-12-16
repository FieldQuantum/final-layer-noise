/-
Root library module for the strict, concrete Lean 4 formalization of
*Classical Sampling of Shallow Two-Dimensional Random Circuits with Weak Final-Layer Noise*
(`paper/main.tex` and `paper/SM.tex`).

Every module below compiles cleanly under `lake env lean -DwarningAsError=true`
with zero `sorry`, `admit`, custom `axiom`, `unsafe`, `opaque`, `constant`,
or `maxHeartbeats` overrides, and depends exclusively on the standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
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
