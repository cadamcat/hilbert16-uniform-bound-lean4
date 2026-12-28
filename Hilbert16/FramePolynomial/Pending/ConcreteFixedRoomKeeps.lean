import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets
variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C} {X : ChartDispersal A word array E}

private theorem leafComponentRoom_congr {Tag : Type} (atlas : PacketAtlas Tag F n b)
    {W W' : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (huses : W.domainUses = W'.domainUses) (hlabels : W.labels = W'.labels) :
    leafComponentRoom atlas W U = leafComponentRoom atlas W' U := by
  unfold leafComponentRoom
  rw [huses, hlabels]

private theorem leafComponentRoom_mono {Tag : Type} (atlas : PacketAtlas Tag F n b)
    (W : PacketRequest m n k b) {U U' : Set (ComplexSpace n)} (hUU' : U ⊆ U') :
    leafComponentRoom atlas W U ⊆ leafComponentRoom atlas W U' := by
  intro x hx
  unfold leafComponentRoom at hx ⊢
  refine ⟨Set.mem_iInter₂.mpr fun u hu => ?_, Set.mem_iInter₂.mpr fun l hl => ?_⟩
  · have hxu := Set.mem_iInter₂.mp hx.1 u hu
    split_ifs at hxu ⊢ with h
    · exact connectedComponentIn_mono _ (Set.inter_subset_inter_right _ hUU') hxu
    · exact Set.mem_univ _
  · have hxl := Set.mem_iInter₂.mp hx.2 l hl
    split_ifs at hxl ⊢ with h
    · exact connectedComponentIn_mono _ (Set.inter_subset_inter_right _ hUU') hxl
    · exact Set.mem_univ _

/- Induct on the retained concrete fixed-room witness. In each constructor,
the final plan keeps the initial plan's labels and uses. Its literal plan
room contains R.larger by hU and hcomponents (component monotonicity for
weighted/charge). The canonical additive prefix room is its fixed radius
ball. Apply fitPlanRoom_keeps with hreal; jet/Taylor raises leave the room
unchanged. Primitive identification retains the whole working request.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158;
07-regular.tex:433–641; 08-mixed.tex:1239–1246; 06-additive.tex:1734–1748. -/
/-- The actual concrete plan preserves a request's room when its fixed
geometry, terminal components and real ordinary domain all contain it. -/
theorem frameConcreteFixedRoom_plan_keeps
    {U : Set (ComplexSpace n)} (fixed : ConcreteChartDispersalFixedRoom X U)
    (R : PacketRequest m n k b) (hU : R.ordinary.larger ⊆ U)
    (hcomponents : R.ordinary.larger ⊆
      leafComponentRoom X.core.toPacketAtlas (X.plan R).working U)
    (hreal : ∀ t : Space n, complexify t ∈ R.ordinary.larger →
      t ∈ X.core.ordinaryDomain) :
    (X.plan R).working.ordinary = R.ordinary := by
  induction fixed with
  | @layer K S Rct N B Φ Xd Cc hC Ad word =>
      let core := layerCore Xd Cc hC Ad word
      let P := (buildInitialSourcePlan core R).toPlannedPacketRequest
      let w := layerPlanSideWeight Ad + layerPresentationSideWeight Ad +
        layerBudgetSideWeight Ad P.working + layerTransitionSideWeight Xd word Ad P.working
      have huse : ((layerChartDispersal Xd Cc hC Ad word
          (layer_chartColumnStructure Xd Cc hC Ad word)).plan R).working.domainUses =
          P.working.domainUses := by
        set_option maxHeartbeats 4000000 in rfl
      have hlab : ((layerChartDispersal Xd Cc hC Ad word
          (layer_chartColumnStructure Xd Cc hC Ad word)).plan R).working.labels =
          P.working.labels := by
        set_option maxHeartbeats 4000000 in rfl
      have hcomp : R.ordinary.larger ⊆
          leafComponentRoom (layerJet Xd Cc hC Ad word).toPacketAtlas P.working
            (layerBoxRoom B (layerChartData Ad)) := by
        rw [← leafComponentRoom_congr ((layerJet Xd Cc hC Ad word).toPacketAtlas) huse hlab]
        exact hcomponents.trans
          (leafComponentRoom_mono ((layerJet Xd Cc hC Ad word).toPacketAtlas) _ inter_subset_left)
      have hkeep : RoomKeepable core R (layerPlanRoom Xd Cc hC Ad word P.working) :=
        ⟨subset_inter (hU.trans inter_subset_left)
          (subset_inter hcomp (hU.trans inter_subset_right)), hreal⟩
      have hfit : (fitPlanRoom P (layerPlanRoom Xd Cc hC Ad word P.working)
          (isOpen_layerPlanRoom Xd Cc hC Ad word P.working)
          (germ_mem_layerPlanRoom Xd Cc hC Ad word P.working) w).working.ordinary = R.ordinary :=
        fitPlanRoom_keeps P (layerPlanRoom Xd Cc hC Ad word P.working)
          (isOpen_layerPlanRoom Xd Cc hC Ad word P.working)
          (germ_mem_layerPlanRoom Xd Cc hC Ad word P.working) hkeep
      have hred : (layerRequestPlan Xd Cc hC Ad word R).working.ordinary =
          (fitPlanRoom P (layerPlanRoom Xd Cc hC Ad word P.working)
            (isOpen_layerPlanRoom Xd Cc hC Ad word P.working)
            (germ_mem_layerPlanRoom Xd Cc hC Ad word P.working) w).working.ordinary := by
        set_option maxHeartbeats 4000000 in rfl
      have hproj : ((layerChartDispersal Xd Cc hC Ad word
          (layer_chartColumnStructure Xd Cc hC Ad word)).plan R).working.ordinary =
          (layerRequestPlan Xd Cc hC Ad word R).working.ordinary := by
        set_option maxHeartbeats 4000000 in rfl
      exact hproj.trans (hred.trans hfit)
  | @stable K S N B Φ Xd Cc hC Ad word =>
      let core := stableCore Xd Cc hC Ad word
      let P := (buildInitialSourcePlan core R).toPlannedPacketRequest
      let w := stablePlanSideWeight Ad + stablePresentationSideWeight Ad +
        stableBudgetSideWeight Ad P.working + stableTransitionSideWeight Xd word Ad P.working
      have huse : ((stableChartDispersal Xd Cc hC Ad word
          (stable_chartColumnStructure Xd Cc hC Ad word)).plan R).working.domainUses =
          P.working.domainUses := by
        set_option maxHeartbeats 4000000 in rfl
      have hlab : ((stableChartDispersal Xd Cc hC Ad word
          (stable_chartColumnStructure Xd Cc hC Ad word)).plan R).working.labels =
          P.working.labels := by
        set_option maxHeartbeats 4000000 in rfl
      have hcomp : R.ordinary.larger ⊆
          leafComponentRoom (stableJet Xd Cc hC Ad word).toPacketAtlas P.working
            (stableBoxRoom B (stableChartData Ad)) := by
        rw [← leafComponentRoom_congr ((stableJet Xd Cc hC Ad word).toPacketAtlas) huse hlab]
        exact hcomponents.trans
          (leafComponentRoom_mono ((stableJet Xd Cc hC Ad word).toPacketAtlas) _ inter_subset_left)
      have hkeep : RoomKeepable core R (stablePlanRoom Xd Cc hC Ad word P.working) :=
        ⟨subset_inter (hU.trans inter_subset_left)
          (subset_inter hcomp (hU.trans inter_subset_right)), hreal⟩
      have hfit : (fitPlanRoom P (stablePlanRoom Xd Cc hC Ad word P.working)
          (isOpen_stablePlanRoom Xd Cc hC Ad word P.working)
          (germ_mem_stablePlanRoom Xd Cc hC Ad word P.working) w).working.ordinary = R.ordinary :=
        fitPlanRoom_keeps P (stablePlanRoom Xd Cc hC Ad word P.working)
          (isOpen_stablePlanRoom Xd Cc hC Ad word P.working)
          (germ_mem_stablePlanRoom Xd Cc hC Ad word P.working) hkeep
      have hred : (stableRequestPlan Xd Cc hC Ad word R).working.ordinary =
          (fitPlanRoom P (stablePlanRoom Xd Cc hC Ad word P.working)
            (isOpen_stablePlanRoom Xd Cc hC Ad word P.working)
            (germ_mem_stablePlanRoom Xd Cc hC Ad word P.working) w).working.ordinary := by
        set_option maxHeartbeats 4000000 in rfl
      have hproj : ((stableChartDispersal Xd Cc hC Ad word
          (stable_chartColumnStructure Xd Cc hC Ad word)).plan R).working.ordinary =
          (stableRequestPlan Xd Cc hC Ad word R).working.ordinary := by
        set_option maxHeartbeats 4000000 in rfl
      exact hproj.trans (hred.trans hfit)
  | @weighted K S Cc word Ad Xd =>
      let core := (Xd.jet Xd.array).toCore Xd.nodes_pos
      let P0 := (buildInitialSourcePlan core R).toPlannedPacketRequest
      let P := raisePlanJetOrder P0 2
      let w := Xd.sideWeight P.working
      have huse : ((Xd.dispersal Xd.array rfl).plan R).working.domainUses =
          P.working.domainUses := by
        set_option maxHeartbeats 4000000 in rfl
      have hlab : ((Xd.dispersal Xd.array rfl).plan R).working.labels =
          P.working.labels := by
        set_option maxHeartbeats 4000000 in rfl
      have hcomp : R.ordinary.larger ⊆
          leafComponentRoom (Xd.jet Xd.array).toPacketAtlas P.working Xd.boxRoom := by
        rw [← leafComponentRoom_congr ((Xd.jet Xd.array).toPacketAtlas) huse hlab]
        exact hcomponents.trans
          (leafComponentRoom_mono ((Xd.jet Xd.array).toPacketAtlas) _ inter_subset_left)
      have hroom : R.ordinary.larger ⊆ Xd.planRoom Xd.array P.working :=
        subset_inter (hU.trans inter_subset_left) (subset_inter hcomp (hU.trans inter_subset_right))
      have hkeep : RoomKeepable core R (Xd.planRoom Xd.array P.working) :=
        ⟨hroom, hreal⟩
      have hfit : (fitPlanRoom P (Xd.planRoom Xd.array P.working)
          (Xd.isOpen_planRoom Xd.array P.working)
          (Xd.germ_mem_planRoom Xd.array P.working) w).working.ordinary = R.ordinary :=
        fitPlanRoom_keeps P (Xd.planRoom Xd.array P.working)
          (Xd.isOpen_planRoom Xd.array P.working)
          (Xd.germ_mem_planRoom Xd.array P.working) hkeep
      have hred : (Xd.plan Xd.array R).working.ordinary =
          (fitPlanRoom P (Xd.planRoom Xd.array P.working)
            (Xd.isOpen_planRoom Xd.array P.working)
            (Xd.germ_mem_planRoom Xd.array P.working) w).working.ordinary := by
        set_option maxHeartbeats 4000000 in rfl
      have hproj : ((Xd.dispersal Xd.array rfl).plan R).working.ordinary =
          (Xd.plan Xd.array R).working.ordinary := by
        set_option maxHeartbeats 4000000 in rfl
      exact hproj.trans (hred.trans hfit)
  | @charge K S Cc G c₀ word Ad Xd =>
      let core := (Xd.jet Xd.array).toCore Xd.nodes_pos
      let P := (buildInitialSourcePlan core R).toPlannedPacketRequest
      let w := Xd.sideWeight P.working
      have huse : ((Xd.dispersal Xd.array rfl).plan R).working.domainUses =
          P.working.domainUses := by
        set_option maxHeartbeats 4000000 in rfl
      have hlab : ((Xd.dispersal Xd.array rfl).plan R).working.labels =
          P.working.labels := by
        set_option maxHeartbeats 4000000 in rfl
      have hcomp : R.ordinary.larger ⊆
          leafComponentRoom (Xd.jet Xd.array).toPacketAtlas P.working Xd.boxRoom := by
        rw [← leafComponentRoom_congr ((Xd.jet Xd.array).toPacketAtlas) huse hlab]
        exact hcomponents.trans
          (leafComponentRoom_mono ((Xd.jet Xd.array).toPacketAtlas) _ inter_subset_left)
      have hroom : R.ordinary.larger ⊆ Xd.planRoom Xd.array P.working :=
        subset_inter (hU.trans inter_subset_left) (subset_inter hcomp (hU.trans inter_subset_right))
      have hkeep : RoomKeepable core R (Xd.planRoom Xd.array P.working) :=
        ⟨hroom, hreal⟩
      have hfit : (fitPlanRoom P (Xd.planRoom Xd.array P.working)
          (Xd.isOpen_planRoom Xd.array P.working)
          (Xd.germ_mem_planRoom Xd.array P.working) w).working.ordinary = R.ordinary :=
        fitPlanRoom_keeps P (Xd.planRoom Xd.array P.working)
          (Xd.isOpen_planRoom Xd.array P.working)
          (Xd.germ_mem_planRoom Xd.array P.working) hkeep
      have hred : (Xd.plan Xd.array R).working.ordinary =
          (fitPlanRoom P (Xd.planRoom Xd.array P.working)
            (Xd.isOpen_planRoom Xd.array P.working)
            (Xd.germ_mem_planRoom Xd.array P.working) w).working.ordinary := by
        set_option maxHeartbeats 4000000 in rfl
      have hproj : ((Xd.dispersal Xd.array rfl).plan R).working.ordinary =
          (Xd.plan Xd.array R).working.ordinary := by
        set_option maxHeartbeats 4000000 in rfl
      exact hproj.trans (hred.trans hfit)
  | @additive K model hmodel Xd Ad word =>
      open Hilbert16.AdditiveA in
      let pd := additivePrefixData_mk hmodel Xd Ad word
      let Y := additiveChartData Ad
      let core := (additiveRawJet hmodel Xd Ad word Y pd).toCore (additiveMap_nodes_pos hmodel Ad)
      let P := buildInitialPlan_local core R
      let w := pd.sideWeight P.working
      have huse : ((canonicalAdditiveChartDispersal hmodel Xd Ad word).plan R).working.domainUses =
          P.working.domainUses := by
        set_option maxHeartbeats 8000000 in rfl
      have hlab : ((canonicalAdditiveChartDispersal hmodel Xd Ad word).plan R).working.labels =
          P.working.labels := by
        set_option maxHeartbeats 8000000 in rfl
      have hcomp : R.ordinary.larger ⊆
          leafComponentRoom_local (additiveRawJet hmodel Xd Ad word Y pd).toPacketAtlas P.working
            (additiveBoxRoom Xd Y ∩ pd.room P.working) := by
        change R.ordinary.larger ⊆
          leafComponentRoom (additiveRawJet hmodel Xd Ad word Y pd).toPacketAtlas P.working
            (additiveBoxRoom Xd Y ∩ Metric.ball (complexify b) (additiveOrdRadius Xd Ad))
        rw [← leafComponentRoom_congr
          ((additiveRawJet hmodel Xd Ad word Y pd).toPacketAtlas) huse hlab]
        exact hcomponents
      have hroom : R.ordinary.larger ⊆ additivePlanRoom hmodel Xd Ad word Y pd P.working :=
        subset_inter (hU.trans inter_subset_left) (subset_inter hcomp (hU.trans inter_subset_right))
      have hkeep : RoomKeepable core R (additivePlanRoom hmodel Xd Ad word Y pd P.working) :=
        ⟨hroom, hreal⟩
      have hfit : (fitPlanRoom P (additivePlanRoom hmodel Xd Ad word Y pd P.working)
          (isOpen_additivePlanRoom hmodel Xd Ad word Y pd P.working)
          (germ_mem_additivePlanRoom hmodel Xd Ad word Y pd P.working) w).working.ordinary =
          R.ordinary :=
        fitPlanRoom_keeps P (additivePlanRoom hmodel Xd Ad word Y pd P.working)
          (isOpen_additivePlanRoom hmodel Xd Ad word Y pd P.working)
          (germ_mem_additivePlanRoom hmodel Xd Ad word Y pd P.working) hkeep
      have hred : (additiveRequestPlan hmodel Xd Ad word Y pd R).working.ordinary =
          (fitPlanRoom P (additivePlanRoom hmodel Xd Ad word Y pd P.working)
            (isOpen_additivePlanRoom hmodel Xd Ad word Y pd P.working)
            (germ_mem_additivePlanRoom hmodel Xd Ad word Y pd P.working) w).working.ordinary := by
        set_option maxHeartbeats 4000000 in rfl
      have hproj : ((canonicalAdditiveChartDispersal hmodel Xd Ad word).plan R).working.ordinary =
          (additiveRequestPlan hmodel Xd Ad word Y pd R).working.ordinary := by
        set_option maxHeartbeats 8000000 in rfl
      exact hproj.trans (hred.trans hfit)
  | @primitiveIdentification K0 K1 model0 model1 A0 word0 array E X0 O fixed0 A1 word1 agreement ih =>
      let c := X0.reidentifyPrimitiveData A1 word1 agreement
      have hwork : ((X0.reidentifyPrimitive A1 word1 agreement).plan R).working =
          (X0.plan R).working := c.working R
      have hatlas : (X0.reidentifyPrimitive A1 word1 agreement).core.toPacketAtlas =
          X0.core.toPacketAtlas := by
        change (X0.reidentifyPrimitive A1 word1 agreement).toFlagRawJet.toPacketAtlas =
          X0.toFlagRawJet.toPacketAtlas
        rw [show (X0.reidentifyPrimitive A1 word1 agreement).toFlagRawJet =
          X0.toFlagRawJet.reidentifyPrimitive A1 word1 agreement from c.jet]
        rfl
      have hcomp0 : R.ordinary.larger ⊆ leafComponentRoom X0.core.toPacketAtlas (X0.plan R).working O := by
        rwa [hatlas, hwork] at hcomponents
      exact (congrArg PacketRequest.ordinary hwork).trans (ih hU hcomp0 hreal)

end Hilbert16.FramePolynomial
