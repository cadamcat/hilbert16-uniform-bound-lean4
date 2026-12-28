import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedFrameBackgrounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedEarlyUnusedSeams
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedFinalUnusedSeam
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedNonterminalUnusedSeam
/-! # Unused transitions on a weighted plan

The three distinguished nodes remain among the retained nodes. At an
inserted band the transition stays on one side of each distinguished
node and uses the corresponding unchanged raw formula. The frame
supplies the comparison for each retained background.
Source: `04-calculus.tex:1107–1137`, `08-mixed.tex:1138–1225`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom Hilbert16.CleanRoom.Refinement

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The weighted plan supplies all evaluated unused mains and
backgrounds whenever its three distinguished nodes are retained and
the support and argument exponents vanish at each inserted coordinate. -/
theorem MixedWeightedChart.unused_on_plan (X : MixedWeightedChart word A)
    {m₀ : ℕ} (node : Fin m₀ ↪o Fin m) (retirement : Fin m)
    (leadRetained : X.lead ∈ range node) (binRetained : X.binNode ∈ range node)
    (retirementRetained : retirement ∈ range node) (limit : X.binLimit = retirement.val + 1)
    (supportUnused : ∀ j ∉ range node, ∀ sign ν,
      exponentOfCoordinates m ν ∈ Function.support (X.array sign).coeff ∪ X.monoid → ν j = 0)
    (exponentUnused : ∀ j ∉ range node, ∀ ν (hν : 0 ≤ ν) i, (X.basePres ν hν).exponent i j = 0)
    (R : PacketRequest m n k b) {test : PacketTest F n b (X.plan X.array R).working}
    (E : PacketEvaluation ((X.jet X.array).toCore X.nodes_pos) test)
    (frame : RootFrame D ((X.jet X.array).toCore X.nodes_pos)) : Unused node E := by
  apply Unused.of_frame_and_raw node frame E
  intro t used inserted z admitted parent child
  rcases lt_trichotomy t.band X.lead with before | equal | after
  · exact X.unused_main_beforeLead E t.sign t.band before t.prefixValues parent child
  · exact (inserted (equal.symm ▸ leadRetained)).elim
  · by_cases final : X.binLimit ≤ t.band.val
    · exact X.unused_main_on_final_plan R E t used after final (supportUnused _ inserted _) (exponentUnused _ inserted)
        (test.admittedRegion_subset_domain E.coverageThreshold _ _ _ admitted) parent child
    · have neRetirement : t.band.val ≠ retirement.val := fun eq =>
        inserted ((Fin.ext eq).symm ▸ retirementRetained)
      have neBin : t.band.val ≠ X.binNode.val := fun eq =>
        inserted ((Fin.ext eq).symm ▸ binRetained)
      have nonterminalChild : t.band.val + 1 < m := by
        have retirementBound := retirement.isLt
        omega
      have sameLimit : t.band.val + 1 < X.binLimit ↔ t.band.val < X.binLimit := by omega
      have sameStage : bandStage X.binNode (t.band.val + 1) = bandStage X.binNode t.band.val := by
        by_cases afterBin : X.binNode.val < t.band.val
        · have afterChild : X.binNode.val < t.band.val + 1 := by omega
          simp only [bandStage, afterBin, afterChild, decide_true]
        · have beforeChild : ¬ X.binNode.val < t.band.val + 1 := by omega
          simp only [bandStage, afterBin, beforeChild, decide_false]
      exact X.unused_main_in_extraction_regime X.array E t.sign t.band t.prefixValues after nonterminalChild
        sameLimit sameStage (supportUnused _ inserted _) (exponentUnused _ inserted) parent child

#print axioms MixedWeightedChart.unused_on_plan

end Hilbert16.MixedLayers
