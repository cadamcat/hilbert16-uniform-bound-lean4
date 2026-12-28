import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedStablePresentationMonoid
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedExponentInsertion
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedSupportContinuation
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedTreeSupport
/-! # The stable support tree at an inserted node

The formal array support and the presentation monoid transport by the same
zero extension. So a label of the refined tree and its zero child at an
inserted node are present together, including the terminal label.
Source: `03-separation.tex:62–76,113–118`, `04-calculus.tex:1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.OneRateLayers Hilbert16.FlagSequences

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}
  {K : ScalarKernel a} {spec : StableSpec} {C : StableCertificate K spec}
  {norm : StableFormalNormalization spec}
  {size : StableLibrarySize norm} {Φ : StableComplexPassage size}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {A : PrimitiveFlagMap (.stable spec C) D} {A' : PrimitiveFlagMap (.stable spec C) D'}

/-- The nonzero array terms and the presentation monoid of the stable
tree are the zero extension of their old union. -/
theorem stableTree_retest_support_image (X : StableChargeDescription Φ) (fit : size.Compatible C)
    (R : PrimitiveRetest A A') (node : R.oldNode = S.oldNode) (word : List (Fin a))
    (lead : stableLeadNode A' = R.oldNode (stableLeadNode A))
    (terminal : Terminal S (stableCore X C fit A word).toPacketAtlas (stableCore X C fit A' word).toPacketAtlas)
    (base : ordinary S S.flag.ordinaryLimit = b) (sign : Bool) :
    extendScaleCoefficient S.oldNode '' {ν : Space m | exponentOfCoordinates m ν ∈
      Function.support (stableExtractedArray X C A word sign).coeff ∪ stableExponentMonoid A} =
      {ν : Space S.scaleCount | exponentOfCoordinates S.scaleCount ν ∈
        Function.support (stableExtractedArray X C A' word sign).coeff ∪ stableExponentMonoid A'} := by
  have mapped : (R.insertion.map : Retest.FlagExponent m → Retest.FlagExponent S.scaleCount) =
      raiseExponent S.oldNode := funext fun ν => by
    rw [← node]
    exact R.toRetestCoordinates.insertion_map_eq_raiseExponent ν
  have monoid := stableExponentMonoid_retest R lead
  rw [mapped] at monoid
  exact terminal.tree_support_image base sign (stableExponentMonoid A) (stableExponentMonoid A') monoid

/-- The selected stable tree retains its zero child at an inserted scale
precisely when it retains the parent. -/
theorem stableTree_retest_unused_zero_child (X : StableChargeDescription Φ) (fit : size.Compatible C)
    (R : PrimitiveRetest A A') (node : R.oldNode = S.oldNode) (word : List (Fin a))
    (lead : stableLeadNode A' = R.oldNode (stableLeadNode A))
    (terminal : Terminal S (stableCore X C fit A word).toPacketAtlas (stableCore X C fit A' word).toPacketAtlas)
    (base : ordinary S S.flag.ordinaryLimit = b) (sign : Bool)
    (j : Fin S.scaleCount) (inserted : j ∉ range S.oldNode) (β : Space j.val) :
    labelAbsent (stableTree X C A' word) sign (PacketLabel.child j β 0) ↔
      labelAbsent (stableTree X C A' word) sign ⟨j.castSucc, β⟩ := by
  have support := stableTree_retest_support_image X fit R node word lead terminal base sign
  have someSupport : ∃ ν : Space S.scaleCount,
      exponentOfCoordinates S.scaleCount ν ∈ Function.support (stableExtractedArray X C A' word sign).coeff ∪
        stableExponentMonoid A' := by
    refine ⟨0, Or.inr ?_⟩
    rw [exponentOfCoordinates_zero]
    exact AddSubmonoid.zero_mem _
  refine supportTree_unused_zero_child_of_nonempty (stableExtractedArray X C A' word) (stableExponentMonoid A')
    (stableExponentMonoid_prefixLeftFinite A') sign j β someSupport ?_
  intro ν member
  have transported : ν ∈ extendScaleCoefficient S.oldNode '' {γ : Space m | exponentOfCoordinates m γ ∈
      Function.support (stableExtractedArray X C A word sign).coeff ∪ stableExponentMonoid A} := by
    rw [support]
    exact member
  obtain ⟨γ, _, rfl⟩ := transported
  exact extendScaleCoefficient_new S.oldNode γ j inserted

#print axioms stableTree_retest_support_image
#print axioms stableTree_retest_unused_zero_child

end Hilbert16.CleanRoom.Refinement
