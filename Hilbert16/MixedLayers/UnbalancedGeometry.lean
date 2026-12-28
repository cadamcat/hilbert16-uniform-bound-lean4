import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.UnbalancedClockData
import Hilbert16.MixedLayers.Pending.UnbalancedLogRowTie
import Hilbert16.MixedLayers.Pending.UnbalancedMechanism
import Hilbert16.MixedLayers.Pending.UnbalancedRatioLater
import Hilbert16.MixedLayers.Pending.UnbalancedRetirementNode
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
/-! # Choice of the geometry of an unbalanced mixed substitution -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology BigOperators

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- The geometry used by both the small-slope and fast-damping chart producers.
Source: `08-mixed.tex:105–127,1166–1214`. -/
theorem nonempty_mixedUnbalancedGeometry (A : PrimitiveFlagMap (.mixed S C) D)
    (dominant : Fin 2) (reg : MixedRegime) (hreg : reg.order = unbalancedMixedOrder dominant)
    (hA : mixedRegime A = reg) : Nonempty (MixedUnbalancedGeometry A dominant) := by
  obtain ⟨g⟩ := nonempty_mixedUnbalancedClockData A dominant reg hreg hA
  obtain ⟨i, hi, hbefore⟩ := (A.primary g.ratioIndex).positive_leading
  obtain ⟨j, hij, hj, hjbefore, hjdep⟩ := exists_unbalancedRetirementNode g i hi
  exact ⟨{
    toMixedUnbalancedClockData := g
    ratioNode := i
    ratio_pos := hi
    ratio_before := hbefore
    ratio_dependent := (A.primary g.ratioIndex).primary_logs i (ne_of_gt hi)
    leading_lt_ratio := unbalanced_ratio_leading_after g i hi hbefore
    log_row_tie := unbalanced_log_row_tie g i hi hbefore
    retirementNode := j
    ratio_lt_retirement := hij
    retirement_pos := hj
    retirement_before := hjbefore
    retirement_dependent := hjdep }⟩

end Hilbert16.MixedLayers
