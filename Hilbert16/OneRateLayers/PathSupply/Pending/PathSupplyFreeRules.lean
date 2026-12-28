import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.AnchorGeometrySameFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartFamilyEvaluation
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeForwardFamilies
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeSourceIngredients
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
import Hilbert16.OneRateLayers.PathSupply.SeedFamily
/-! # Path supply with a closed class of explicit free-node paths -/

noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The path supply of a chart dispersal, with explicit free-node provenance.
Source: `02-flags.tex:288–774`; `03-separation.tex:78–112,1211–1287,1335–1374`;
`04-calculus.tex:34–77,704–794`. -/
theorem exists_pathSupply_freeRules (X : ChartDispersal A word array E) :
    ∃ Good : PacketPathState X.core → Prop,
      (∀ s, Good s → ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (s.evaluation ()) ∧
        ChartTestRooms E (s.family.test ()) ∧ ∃ R₀, s.request = (X.plan R₀).working) ∧
      (∀ s, Good s → FollowsFreeRules (s.family.test ()).path) ∧
      (∀ s, Good s → ∀ (R' : PacketRequest m n k b) (_ : LaterRequestExtension s.request R'),
        ∃ s', Good s' ∧ R'.Refines s'.request ∧ LaterRequestExtension s.request s'.request ∧
          s'.request.retainedJoins = R'.retainedJoins ∧
          SamePacketPath (s.family.test ()) (s'.family.test ()) ∧
          (s.family.test ()).workingAnchor ≤ (s'.family.test ()).workingAnchor ∧
          (s'.evaluation ()).lift = (s.evaluation ()).lift ∧
          (∀ sign j, j ∈ s.request.retainedJoins →
            (s'.family.test ()).geometry.epsilon j = (s.family.test ()).geometry.epsilon j ∧
            ∀ u, ((s'.family.test ()).geometry.room sign j).start < u →
              ((s.family.test ()).geometry.room sign j).start < u →
              ((s'.family.test ()).geometry.room sign j).good u =
                ((s.family.test ()).geometry.room sign j).good u) ∧
          (∀ sign j, j ∈ s.request.retainedJoins →
            ∀ z ∈ ((s'.family.test ()).geometry.room sign j).collar,
              ((s.family.test ()).geometry.room sign j).start < z.re →
                z ∈ ((s.family.test ()).geometry.room sign j).collar) ∧
          R'.collarWindowConstant ≤ s'.request.collarWindowConstant) ∧
      ∃ rateConstant : ℝ, 0 < rateConstant ∧
      (∀ V : PacketAvailability X.core X.plan, (∀ h, Good (V.state h)) →
        (∀ s, Good s → ∃ h, V.state h = s) →
          ∃ Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop,
            (∀ R S, Certified R S → S.LabelGrowth X.growthBound) ∧
            ForwardFamilyClauses V rateConstant X.growthBound Certified) ∧
      ∀ (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
        (T : PacketTargets X.core (X.plan R).working),
        (∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) →
        ∃ I : IndependentAnchorTests T (X.plan R).comparisons,
          Nonempty (OrdinaryAnchorProfileData I) ∧
          (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
          (∀ q, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (I.evaluation q)) ∧
          Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
          Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
          (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
            (I.family.test q).path.referenceLog i u ≤
              rateConstant * (I.family.test q).path.rate i u) ∧
          ∀ q, ∃ s, Good s ∧ s.request = (X.plan R).working ∧
            HEq (s.family.test ()) (I.family.test q) ∧ (s.evaluation ()).lift = (I.evaluation q).lift := by
  classical
  refine ⟨PlannedFreeStateWithRooms X, ?_, ?_, suppliedFreeState_continue X, ?_⟩
  · intro s hs
    exact ⟨hs.1.1.1.1, hs.2, hs.1.2⟩
  · intro s hs
    exact hs.1.1.2
  · exact ⟨2, by norm_num,
      fun V hV hall => ⟨SuppliedFreeCertified X, fun _ _ h => h.1,
        suppliedFreeState_forwardFamilies X V hV hall⟩,
      suppliedFree_anchorFamilies X⟩

end Hilbert16.OneRateLayers.ChartDispersal
