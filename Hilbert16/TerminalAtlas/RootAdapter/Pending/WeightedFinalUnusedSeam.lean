import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.CleanRoom.Calculus.RequestedMainRaw
import Hilbert16.CleanRoom.RetestHistories
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Negative
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.RawIdentity
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.RawParent
import Hilbert16.MixedLayers.Weighted.Pending.TransitionEvaluation
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FlagPresentationUnusedExtraction
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix
/-! # The unused seam at a terminal weighted transition

The zero child of an unused coordinate keeps the final extraction.
At the terminal label the plan's fitted ordinary component reads that
extraction through the actual ordinary coefficient germ.
Source: `04-calculus.tex:95–109,245–268,1107–1137`, `08-mixed.tex:1138–1225`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.Refinement
open scoped Topology
open private MixedWeightedChart.raw_value from Hilbert16.MixedLayers.Weighted.Pending.TransitionEvaluation
open private finalZero_rawFun_parent_neg finalZero_rawFun_child_neg from
  Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Negative

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The selected weighted plan pays a final unused seam between the
actual parent and its terminal zero child. -/
theorem MixedWeightedChart.unused_main_on_final_plan (X : MixedWeightedChart word A)
    (R : PacketRequest m n k b) {test : PacketTest F n b (X.plan X.array R).working}
    (E : PacketEvaluation ((X.jet X.array).toCore X.nodes_pos) test)
    (t : TransitionRequest m) (used : t ∈ (X.plan X.array R).working.transitions)
    (afterLead : X.lead < t.band) (finalBand : X.binLimit ≤ t.band.val)
    (supportUnused : ∀ ν : Space m,
      exponentOfCoordinates m ν ∈ Function.support (X.array t.sign).coeff ∪ X.monoid → ν t.band = 0)
    (exponentUnused : ∀ ν (hν : 0 ≤ ν) i, (X.basePres ν hν).exponent i t.band = 0)
    {z : ℂ} (room : z ∈ (test.geometry.room t.sign t.band).domain)
    (parentDomain : z ∈ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (childDomain : z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues 0)) :
    UnusedSeam ((X.jet X.array).toCore X.nodes_pos).toPacketAtlas t.band t.prefixValues t.sign
      (test.input z) (E.lift t.sign t.band) (E.raw t.sign (PacketLabel.child t.band t.prefixValues 0)).lift := by
  classical
  let core := (X.jet X.array).toCore X.nodes_pos
  let parent : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let child := PacketLabel.child t.band t.prefixValues 0
  let P := (buildInitialSourcePlan core R).toPlannedPacketRequest
  let W := (raisePlanJetOrder P 2).working
  have ordinaryInput : complexOrdinaryPart (test.input z) = test.ordinary.value z := by
    funext i
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have ordinary : complexOrdinaryPart (test.input z) ∈ X.planRoom X.array P.working := by
    rw [ordinaryInput]
    exact fitPlanRoom_inside (w := X.sideWeight W)
      (raisePlanJetOrder P 2) _ (X.isOpen_planRoom X.array W)
      (X.germ_mem_planRoom X.array W) (test.room_ordinary_range room).2
  have localRoom : ∀ᶠ x in 𝓝 (test.input z), complexOrdinaryPart x ∈ X.planRoom X.array P.working :=
    (isOpen_complexOrdinaryPreimage (X.isOpen_planRoom X.array _)).eventually_mem ordinary
  have bandPositive : 0 < t.band.val := (Nat.zero_le X.lead.val).trans_lt afterLead
  have bothAbsent : labelAbsent (X.jet X.array).tree t.sign child ↔ labelAbsent (X.jet X.array).tree t.sign parent :=
    supportTree_unused_zero_child X.array X.monoid X.monoid_finite t.sign t.band bandPositive t.prefixValues supportUnused
  have localEq : X.rawFun X.array t.sign child =ᶠ[𝓝 (test.input z)] X.rawFun X.array t.sign parent := by
    by_cases missing : labelAbsent (X.jet X.array).tree t.sign parent
    · have parentDepth : parent.1 ≠ 0 := fun eq => bandPositive.ne' (congrArg Fin.val eq)
      have childDepth : child.1 ≠ 0 := by
        intro eq
        have impossible : t.band.val + 1 = 0 := congrArg Fin.val eq
        omega
      simp only [MixedWeightedChart.rawFun, ite_eq_right parentDepth, ite_eq_right childDepth,
        ite_eq_left missing, ite_eq_left (bothAbsent.mpr missing)]
      rfl
    · by_cases charge : 0 ≤ X.charge t.prefixValues
      · have childPresent := fun h => missing (bothAbsent.mp h)
        have zeroChild : 0 ∈ core.tree.children t.sign t.band t.prefixValues := by
          by_contra absentZero
          apply childPresent
          refine ⟨t.band, rfl, ?_⟩
          change (Fin.snoc t.prefixValues 0 : Space (t.band.val + 1)) (Fin.last t.band.val) ∉
            core.tree.children t.sign t.band (fun i => (Fin.snoc t.prefixValues 0 : Space (t.band.val + 1)) i.castSucc)
          simpa only [Fin.snoc_last, Fin.snoc_castSucc] using absentZero
        have cutPositive : 0 < ((X.plan X.array R).truncation t used).cutoff :=
          sourcePrefixTruncation_positive core.tree t.sign t.band t.prefixValues t.budget
        have included := (((X.plan X.array R).truncation t used).exact_terms 0).mpr ⟨zeroChild, cutPositive⟩
        have extract := ((X.pres _ charge true (X.finalBin t.prefixValues)).extract_snoc_zero_of_unused t.band
          (fun i => exponentUnused _ charge i) t.prefixValues).2
        filter_upwards [localRoom] with x hx
        rw [finalTransition_child_eq X X.array rfl R t used afterLead charge finalBand 0 included x hx,
          X.finalBin_snoc _ _ _ finalBand, congrFun extract x,
          X.final_rawFun_parent X.array t missing afterLead charge finalBand] <;> rfl
      · exact Eventually.of_forall fun x =>
          (finalZero_rawFun_child_neg X X.array t afterLead charge rfl 0 x).trans
            (finalZero_rawFun_parent_neg X X.array t missing afterLead charge x).symm
  obtain ⟨left, _⟩ := (E.raw t.sign parent).sample_representative parentDomain
  obtain ⟨right, _⟩ := (E.raw t.sign child).sample_representative childDomain
  refine ⟨⟨left.representative, left.contains, left.same_lift.trans (E.raw_lift t.sign t.band t.prefixValues)⟩, right, ?_⟩
  filter_upwards [((core.raw t.sign parent).domain_open left.representative).eventually_mem left.contains,
    ((core.raw t.sign child).domain_open right.representative).eventually_mem right.contains, localEq] with x hx hy eq
  exact (MixedWeightedChart.raw_value X X.array t.sign child _ x hy).trans
    (eq.trans (MixedWeightedChart.raw_value X X.array t.sign parent _ x hx).symm)

#print axioms MixedWeightedChart.unused_main_on_final_plan

end Hilbert16.MixedLayers
