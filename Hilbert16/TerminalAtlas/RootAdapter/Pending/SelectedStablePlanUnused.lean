import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CohortPlannedUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.InitialSourceZeroChild
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateLeading
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OneRatePlanRoomShape
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedStableTreeAbsence
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedPrimitiveAtlas
import Hilbert16.TerminalAtlas.RootAdapter.Pending.StableNonterminalUnusedGerm
import Hilbert16.TerminalAtlas.RootAdapter.Pending.StableTerminalUnusedGerm
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedFrameBackgrounds
/-! # Unused zero children on the selected stable plan

At an inserted cut the native support compares absence of the parent
and its zero child. The source window requests the terminal zero
child of a present parent on its fringe. Its coefficient is read on the fitted
ordinary room. Restriction retains the same seams on the selected datum.
Source: `04-calculus.tex:95–109,1107–1137`, `07-regular.tex:478–509`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.EliminationCharts Hilbert16.RawPackets

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {K : ScalarKernel a}
  {spec : StableSpec} {C : StableCertificate K spec}
  {norm : StableFormalNormalization spec} {size : StableLibrarySize norm} {Φ : StableComplexPassage size}
  {D : RealFlagCoordinates F n b}
  {D' : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {A : PrimitiveFlagMap (.stable spec C) D} {A' : PrimitiveFlagMap (.stable spec C) D'}

/-- The native stable plan pays both unused comparisons on any test
whose representatives are the actual parent and zero child. -/
theorem stable_unused_on_retested_plan (X : StableChargeDescription Φ) (fit : size.Compatible C)
    (R : PrimitiveRetest A A') (sameNode : R.oldNode = S.oldNode) (word : List (Fin a))
    (terminal : Terminal S (stableCore X C fit A word).toPacketAtlas (stableCore X C fit A' word).toPacketAtlas)
    (base : ordinary S S.flag.ordinaryLimit = b)
    (W : PacketRequest S.scaleCount S.ordinaryCount S.freeCount S.flag.ordinaryLimit)
    {test : PacketTest S.signature S.ordinaryCount S.flag.ordinaryLimit
      ((stableRequestPlan X C fit A' word) W).working}
    (Ev : PacketEvaluation (stableCore X C fit A' word) test) : Unused S.oldNode Ev := by
  classical
  let core := stableCore X C fit A' word
  let window := (buildInitialSourcePlan core W).working
  have frame : RootFrame D' core :=
    ⟨rfl, stableChartExtension A', flagChartRegular (stableChartExtension A'), HEq.rfl, HEq.rfl, fun _ _ => HEq.rfl⟩
  apply Unused.of_frame_and_raw S.oldNode frame Ev
  intro t used inserted z admitted inParent inChild
  let j := t.band
  let α := t.prefixValues
  have outside : j ∉ range R.oldNode := by rw [sameNode]; exact inserted
  have absent := stableTree_retest_unused_zero_child X fit R sameNode word
    (stableLeading_retest R).1 terminal base t.sign j inserted α
  obtain ⟨left, _⟩ := (Ev.raw t.sign ⟨j.castSucc, α⟩).sample_representative inParent
  obtain ⟨right, _⟩ := (Ev.raw t.sign (PacketLabel.child j α 0)).sample_representative inChild
  have leftAt : RepresentativeAt (core.raw t.sign ⟨j.castSucc, α⟩) (Ev.lift t.sign j) (test.input z) :=
    ⟨left.representative, left.contains, left.same_lift.trans (Ev.raw_lift t.sign j α)⟩
  by_cases nonterminal : j.val + 1 < S.scaleCount
  · exact stableCore_unused_nonterminal_germ X fit R word t.sign j outside nonterminal α absent leftAt right
  · have last : j.val + 1 = S.scaleCount := le_antisymm j.isLt (le_of_not_gt nonterminal)
    have requested : ¬ labelAbsent (stableTree X C A' word) t.sign ⟨j.castSucc, α⟩ →
        window.RequestedMainLabel t.sign (PacketLabel.child j α 0) := by
      intro present
      have zeroChild : 0 ∈ core.tree.children t.sign j α := by
        by_contra missing
        apply present (absent.mp ?_)
        refine ⟨j, rfl, ?_⟩
        change (Fin.snoc α 0 : Space (j.val + 1)) (Fin.last j.val) ∉
          core.tree.children t.sign j (fun i => (Fin.snoc α 0 : Space (j.val + 1)) i.castSucc)
        simpa only [Fin.snoc_last, Fin.snoc_castSucc] using missing
      exact initial_source_zero_child_label core W t used zeroChild
    have inRoom := test.admittedRegion_subset_domain Ev.coverageThreshold t.sign j .fringe admitted
    have ordinary : complexOrdinaryPart (test.input z) ∈ stablePlanRoom X C fit A' word window := by
      rw [FlagRawJet.ChartShrink.complexOrdinaryPart_input]
      exact stableRequestPlan_ordinary_inside_initialSource X C fit A' word W (test.room_ordinary_range inRoom).2
    exact stableCore_unused_terminal_germ X fit R word t.sign j outside last α absent leftAt right
      window requested ordinary

#print axioms stable_unused_on_retested_plan
end Hilbert16.CleanRoom.Refinement
