/-
Root library module for the strict, concrete Lean 4 formalization of
*Vanishing noise erases quantum sampling advantage*
(repository manuscript plus the arXiv sources pinned in ARXIV.md).

Run `lake env python3 verify_paper.py` to rebuild all three libraries, check statement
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

-- Two conditional comparisons on the same physical circuit
import Paper.BandGeometry
import Paper.BandColumns
import Paper.BandChain
import Paper.BandMean
import Paper.BandSum
import Paper.BandSplit

-- Summable unread blocks and the refined estimate
import Paper.BandTail
import Paper.BandCorner
import Paper.BandIncrement
import Paper.BandReserve
import Paper.BandRow
import Paper.BandAggregate
import Paper.BandScale
import Paper.BandMask
import Paper.BandAccuracy
import Paper.BandReadout
import Paper.BandBudget
import Paper.TheoremTwo

-- Independent SU(4) gates and the encoded sampler
import Paper.SpecialHaar
import Paper.PhaseCircuit
import Paper.PhaseMean
import Paper.PhaseReady
import Paper.SpecialRefined
import Paper.SpecialReadout
import Paper.ArxivTwo
import Paper.ArxivBounds
import Paper.SingleQubit

-- Fixed masks and nonunital readout
import Paper.SpecialMarginal
import Paper.SpecialNonunital

-- Product bases and global observables
import Paper.ProductEffects
import Paper.ProductKernel
import Paper.ProductRounding
import Paper.ProductLaw
import Paper.ProductSampler
import Paper.ObservableMean
import Paper.ArxivObservable
import Paper.WalshRank
import Paper.PairedParity

-- ArXiv Theorem 2, finite-input column sampler and bit costs
import Paper.BinaryCost
import Paper.GateHistoryBase
import Paper.GateHistory
import Paper.ColumnAccuracy
import Paper.ColumnArithmetic
import Paper.ColumnBitDraw
import Paper.ColumnBitSweep
import Paper.ColumnBudget
import Paper.ColumnContract
import Paper.ColumnDP
import Paper.ColumnDPBase
import Paper.ColumnDPCost
import Paper.ColumnFactorBits
import Paper.ColumnGrowth
import Paper.ColumnInput
import Paper.ColumnLocal
import Paper.ColumnMean
import Paper.ColumnNoise
import Paper.ColumnOracle
import Paper.ColumnPack
import Paper.ColumnPackBase
import Paper.ColumnParameters
import Paper.ColumnPrecision
import Paper.ColumnPrecisionBase
import Paper.ColumnPrecisionRule
import Paper.ColumnProfile
import Paper.ColumnProgram
import Paper.ColumnReadout
import Paper.ColumnRefine
import Paper.ColumnSample
import Paper.ColumnSchedule
import Paper.ColumnSweep
import Paper.ColumnTheorem
import Paper.ColumnTime
