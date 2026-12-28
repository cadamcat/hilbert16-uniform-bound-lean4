import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `CleanedZeroPrefixFamily`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Cleanup`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- One finite family of cleaned transitions, all differentiated in the
independent variables. Truncations precede the family and every requested
derivative shares a constant and a numerical far threshold.
Source: 04-calculus.tex:494–537. -/
structure CleanedZeroPrefixFamily {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (A : ControlledPacketTests F b P.working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) where
  constant : ℝ
  constant_positive : 0 < constant
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- The cleaned transition uses all terms at the same admitted point.
  Source: 04-calculus.tex:46–77,494–537,569–586. -/
  transition : ∀ i t (ht : t ∈ P.working.transitions), t.prefixValues = 0 →
    FormulaEvaluation (E i) (cleanedTransitionFormula C t (P.truncation t ht).terms)
      ((A.test i).admittedRegion threshold t.sign t.band .fringe)
  estimate : ∀ i t ht (hzero : t.prefixValues = 0) word,
    word ∈ P.working.derivatives → ∀ z,
    z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
    (A.test i).workingAnchor ≤ z.re → threshold.Ready (A.test i).path z.re →
      ‖(transition i t ht hzero).jet word z‖ ≤ constant * Real.exp
        (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)
