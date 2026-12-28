import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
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
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerLeafBridge
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomGerm
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerRawValue
import Hilbert16.OneRateLayers.Pending.LayerTerminalCoefficient
import Hilbert16.OneRateLayers.Pending.LayerTerminalLeafBall
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRawValue
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalCoefficient
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalLeafBall
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableLeafBridge
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerPrefixUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerRawLatePrefix
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateLeading
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateTerminalLimit
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedLayerTreeAbsence
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedStableTreeAbsence
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedLayerPlanUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedStablePlanUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.StablePrefixUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.StableRawLatePrefix
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # Layers and stable blocks do not use an inserted node

The prefix value at an inserted node is the prefix value of its zero child.
Up to the leading node both are the central function. At the last node the
prefix value is the terminal value of the chart, an ordinary function on the
box room.
Source: `07-regular.tex:433–509`, `04-calculus.tex:95–109,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.EliminationCharts Hilbert16.PacketCalculus Hilbert16.FlagSequences

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {K : ScalarKernel a}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}

section Layer

variable {spec : LayerSpec} {C : LayerCertificate K spec} {rect : LayerRectification spec}
  {norm : LayerFormalNormalization rect} {size : LayerLibrarySize norm} {Φ : LayerComplexPassage size}
  {A : PrimitiveFlagMap (.layer spec C) D} {A' : PrimitiveFlagMap (.layer spec C) D'}

/-- A layer does not use an inserted node.
Source: `07-regular.tex:433–509`, `04-calculus.tex:95–109,1107–1137`. -/
theorem layer_unusedFamily (X : LayerChargeDescription Φ) (fit : size.Compatible C)
    (R : PrimitiveRetest A A') (sameNode : R.oldNode = S.oldNode) (word : List (Fin a))
    (terminal : Terminal S (layerCore X C fit A word).toPacketAtlas (layerCore X C fit A' word).toPacketAtlas)
    (base : ordinary S S.flag.ordinaryLimit = b) (j : Fin S.scaleCount) (inserted : j ∉ range S.oldNode) :
    UnusedFamily (layerCore X C fit A' word).coefficientFamily (layerBoxRoom size (layerChartData A')) j := by
  classical
  let core := layerCore X C fit A' word
  have outside : j ∉ range R.oldNode := by rw [sameNode]; exact inserted
  have noLead : (layerLeadNode A').val ≠ j.val := fun same =>
    outside ⟨layerLeadNode A,(layerLeading_retest R).1.symm.trans (Fin.ext same)⟩
  have parentLast : (j.castSucc : Fin (S.scaleCount + 1)) ≠ Fin.last S.scaleCount := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have childRoot (α : Space j.val) : (PacketLabel.child j α 0).1 ≠ 0 := fun eq => Nat.succ_ne_zero j.val (congrArg Fin.val eq)
  have parentRoot (positive : 0 < j.val) : (j.castSucc : Fin (S.scaleCount + 1)) ≠ 0 := fun eq => positive.ne' (congrArg Fin.val eq)
  have late_parent (sign : Bool) (α : Space j.val) (late : (layerLeadNode A').val < j.val)
      (present : ¬ labelAbsent (layerTree X C A' word) sign ⟨j.castSucc,α⟩) :
      layerRawFun X C A' word sign ⟨j.castSucc,α⟩ = layerPrefixValue X C word (layerChartData A') j.val j.isLt.le α := by
    unfold layerRawFun
    rw [ite_eq_right (parentRoot ((Nat.zero_le _).trans_lt late)),ite_eq_right present,dite_eq_right parentLast,
      ite_eq_right (show ¬ (⟨j.castSucc,α⟩ : PacketLabel S.scaleCount).1.val ≤ _ from not_le_of_gt late)]
    rfl
  refine UnusedFamily.of_support core (layerExtractedArray X C A' word) (layerExponentMonoid A')
    (layerExponentMonoid_prefixLeftFinite A') rfl (fun sign => ⟨0,.inr ?_⟩) (fun sign ν member => ?_)
    (fun sign α positive (absent : labelAbsent (layerTree X C A' word) sign ⟨j.castSucc,α⟩) r x _ => ?_) (fun later sign α
      (childPresent : ¬ labelAbsent (layerTree X C A' word) sign (PacketLabel.child j α 0))
      (parentPresent : 0 < j.val → ¬ labelAbsent (layerTree X C A' word) sign ⟨j.castSucc,α⟩) r s x _ _ _ => ?_)
    (fun final sign α (childPresent : ¬ labelAbsent (layerTree X C A' word) sign (PacketLabel.child j α 0))
      (parentPresent : 0 < j.val → ¬ labelAbsent (layerTree X C A' word) sign ⟨j.castSucc,α⟩) => ?_)
  · rw [exponentOfCoordinates_zero]
    exact AddSubmonoid.zero_mem _
  · have image := layerTree_retest_support_image X fit R sameNode word (layerLeading_retest R).1 terminal base sign
    have transported : ν ∈ extendScaleCoefficient S.oldNode '' {γ : Space m | exponentOfCoordinates m γ ∈
        Function.support (layerExtractedArray X C A word sign).coeff ∪ layerExponentMonoid A} := by
      rw [image]
      exact member
    obtain ⟨γ,_,rfl⟩ := transported
    exact extendScaleCoefficient_new S.oldNode γ j inserted
  · refine (layerCore_raw_value X C fit A' word sign _ r x).trans ?_
    unfold layerRawFun
    rw [ite_eq_right (parentRoot positive),ite_eq_left absent]
  · refine (layerCore_raw_value X C fit A' word sign _ s x).trans
      (Eq.trans ?_ (layerCore_raw_value X C fit A' word sign _ r x).symm)
    have childLast : (PacketLabel.child j α 0).1 ≠ Fin.last S.scaleCount := fun eq => later.ne (congrArg Fin.val eq)
    by_cases late : (layerLeadNode A').val < j.val
    · rw [late_parent sign α late (parentPresent ((Nat.zero_le _).trans_lt late))]
      unfold layerRawFun
      have childLate : ¬ (PacketLabel.child j α 0).1.val ≤ (layerLeadNode A').val :=
        not_le_of_gt (late.trans (Nat.lt_succ_self _))
      rw [ite_eq_right (childRoot α),ite_eq_right childPresent,dite_eq_right childLast,ite_eq_right childLate]
      exact congrFun (layerPrefix_snoc_zero_of_unused X word R (layerChartData A') j outside α).2 x
    · have childEarly : (PacketLabel.child j α 0).1.val ≤ (layerLeadNode A').val := by
        change j.val + 1 ≤ (layerLeadNode A').val
        omega
      have parentEarly : (⟨j.castSucc,α⟩ : PacketLabel S.scaleCount).1.val ≤ (layerLeadNode A').val := le_of_not_gt late
      unfold layerRawFun
      rw [ite_eq_right (childRoot α),ite_eq_right childPresent,dite_eq_right childLast,ite_eq_left childEarly]
      by_cases positive : 0 < j.val
      · rw [ite_eq_right (parentRoot positive),ite_eq_right (parentPresent positive),dite_eq_right parentLast,
          ite_eq_left parentEarly]
      · rw [ite_eq_left (show (j.castSucc : Fin (S.scaleCount + 1)) = 0 from Fin.ext (Nat.eq_zero_of_not_pos positive))]
  · have late : (layerLeadNode A').val < j.val := by
      have bound := (layerLeadNode A').isLt
      omega
    have present := parentPresent ((Nat.zero_le _).trans_lt late)
    obtain ⟨Λ,domainΛ,valueΛ⟩ := exists_leaf_on_room (k := S.freeCount) (sign := sign) (j := j)
      ((layerJet X C fit A' word).coefficient sign) (layerPlanRoom X C fit A' word) (isOpen_layerPlanRoom X C fit A' word)
      (germ_mem_layerPlanRoom X C fit A' word) (isOpen_layerBoxRoom size (layerChartData A'))
      (germ_mem_layerBoxRoom size fit (layerChartData A')) (layerLeafValue X C word A')
      (fun ν => by
        obtain ⟨r,M,positive,_,ball⟩ := layerLeafValue_ball_bound X C word A' ν
        exact fun w hw => (ball w hw).1 w (Metric.mem_ball_self positive))
      (fun W β last named w hw => (layerCoefficient_eq_leafValue X C fit A' word W sign β last named hw).2) final α
    refine ⟨Λ,domainΛ.ge,fun r x hx _ => ?_⟩
    have inside : x ∈ layerPrefixDomain X C word (layerChartData A') j.val := by
      have parentRaw := layerCore_raw_late_prefix X fit A' word sign j α late
      unfold layerPrefixRaw at parentRaw
      rw [ite_eq_right present,
        dite_eq_right (show ¬ (⟨j.castSucc,α⟩ : PacketLabel S.scaleCount).1.val ≤ _ from not_le_of_gt late)] at parentRaw
      have read : ∀ (r : ((layerCore X C fit A' word).raw sign ⟨j.castSucc,α⟩).Representative) x,
          x ∈ ((layerCore X C fit A' word).raw sign ⟨j.castSucc,α⟩).domain r →
            x ∈ layerPrefixDomain X C word (layerChartData A') j.val := by
        rw [parentRaw]
        exact fun _ _ h => h
      exact read r x hx
    obtain ⟨domain,values⟩ := layerPrefix_snoc_zero_of_unused X word R (layerChartData A') j outside α
    have lastValue (d : ℕ) (bound : d ≤ S.scaleCount) (top : d = S.scaleCount) (γ : Space d)
        (y : ComplexSpace (S.ordinaryCount + S.freeCount)) (hy : y ∈ layerPrefixDomain X C word (layerChartData A') d) :
        layerPrefixValue X C word (layerChartData A') d bound γ y =
          layerLeafValue X C word A' (fun l => γ (Fin.cast top.symm l)) (complexOrdinaryPart y) := by
      subst d
      exact layerPrefixValue_last_eq_leafValue X C word A' γ y hy
    refine (layerCore_raw_value X C fit A' word sign _ r x).trans ?_
    rw [late_parent sign α late present,← congrFun values x,valueΛ,
      lastValue (j.val + 1) j.isLt final (Fin.snoc α 0) x (domain.symm ▸ inside),
      ← terminalExponent_zero_child j α (Fin.ext final)]
    rfl

end Layer

section Stable

variable {spec : StableSpec} {C : StableCertificate K spec} {norm : StableFormalNormalization spec}
  {size : StableLibrarySize norm} {Φ : StableComplexPassage size}
  {A : PrimitiveFlagMap (.stable spec C) D} {A' : PrimitiveFlagMap (.stable spec C) D'}

/-- A stable block does not use an inserted node.
Source: `07-regular.tex:433–509`, `04-calculus.tex:95–109,1107–1137`. -/
theorem stable_unusedFamily (X : StableChargeDescription Φ) (fit : size.Compatible C)
    (R : PrimitiveRetest A A') (sameNode : R.oldNode = S.oldNode) (word : List (Fin a))
    (terminal : Terminal S (stableCore X C fit A word).toPacketAtlas (stableCore X C fit A' word).toPacketAtlas)
    (base : ordinary S S.flag.ordinaryLimit = b) (j : Fin S.scaleCount) (inserted : j ∉ range S.oldNode) :
    UnusedFamily (stableCore X C fit A' word).coefficientFamily (stableBoxRoom size (stableChartData A')) j := by
  classical
  let core := stableCore X C fit A' word
  have outside : j ∉ range R.oldNode := by rw [sameNode]; exact inserted
  have noLead : (stableLeadNode A').val ≠ j.val := fun same =>
    outside ⟨stableLeadNode A,(stableLeading_retest R).1.symm.trans (Fin.ext same)⟩
  have parentLast : (j.castSucc : Fin (S.scaleCount + 1)) ≠ Fin.last S.scaleCount := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have childRoot (α : Space j.val) : (PacketLabel.child j α 0).1 ≠ 0 := fun eq => Nat.succ_ne_zero j.val (congrArg Fin.val eq)
  have parentRoot (positive : 0 < j.val) : (j.castSucc : Fin (S.scaleCount + 1)) ≠ 0 := fun eq => positive.ne' (congrArg Fin.val eq)
  have late_parent (sign : Bool) (α : Space j.val) (late : (stableLeadNode A').val < j.val)
      (present : ¬ labelAbsent (stableTree X C A' word) sign ⟨j.castSucc,α⟩) :
      stableRawFun X C A' word sign ⟨j.castSucc,α⟩ = stablePrefixValue X C word (stableChartData A') j.val j.isLt.le α := by
    unfold stableRawFun
    rw [ite_eq_right (parentRoot ((Nat.zero_le _).trans_lt late)),ite_eq_right present,dite_eq_right parentLast,
      ite_eq_right (show ¬ (⟨j.castSucc,α⟩ : PacketLabel S.scaleCount).1.val ≤ _ from not_le_of_gt late)]
    rfl
  refine UnusedFamily.of_support core (stableExtractedArray X C A' word) (stableExponentMonoid A')
    (stableExponentMonoid_prefixLeftFinite A') rfl (fun sign => ⟨0,.inr ?_⟩) (fun sign ν member => ?_)
    (fun sign α positive (absent : labelAbsent (stableTree X C A' word) sign ⟨j.castSucc,α⟩) r x _ => ?_) (fun later sign α
      (childPresent : ¬ labelAbsent (stableTree X C A' word) sign (PacketLabel.child j α 0))
      (parentPresent : 0 < j.val → ¬ labelAbsent (stableTree X C A' word) sign ⟨j.castSucc,α⟩) r s x _ _ _ => ?_)
    (fun final sign α (childPresent : ¬ labelAbsent (stableTree X C A' word) sign (PacketLabel.child j α 0))
      (parentPresent : 0 < j.val → ¬ labelAbsent (stableTree X C A' word) sign ⟨j.castSucc,α⟩) => ?_)
  · rw [exponentOfCoordinates_zero]
    exact AddSubmonoid.zero_mem _
  · have image := stableTree_retest_support_image X fit R sameNode word (stableLeading_retest R).1 terminal base sign
    have transported : ν ∈ extendScaleCoefficient S.oldNode '' {γ : Space m | exponentOfCoordinates m γ ∈
        Function.support (stableExtractedArray X C A word sign).coeff ∪ stableExponentMonoid A} := by
      rw [image]
      exact member
    obtain ⟨γ,_,rfl⟩ := transported
    exact extendScaleCoefficient_new S.oldNode γ j inserted
  · refine (stableCore_raw_value X C fit A' word sign _ r x).trans ?_
    unfold stableRawFun
    rw [ite_eq_right (parentRoot positive),ite_eq_left absent]
  · refine (stableCore_raw_value X C fit A' word sign _ s x).trans
      (Eq.trans ?_ (stableCore_raw_value X C fit A' word sign _ r x).symm)
    have childLast : (PacketLabel.child j α 0).1 ≠ Fin.last S.scaleCount := fun eq => later.ne (congrArg Fin.val eq)
    by_cases late : (stableLeadNode A').val < j.val
    · rw [late_parent sign α late (parentPresent ((Nat.zero_le _).trans_lt late))]
      unfold stableRawFun
      have childLate : ¬ (PacketLabel.child j α 0).1.val ≤ (stableLeadNode A').val :=
        not_le_of_gt (late.trans (Nat.lt_succ_self _))
      rw [ite_eq_right (childRoot α),ite_eq_right childPresent,dite_eq_right childLast,ite_eq_right childLate]
      exact congrFun (stablePrefix_snoc_zero_of_unused X word R (stableChartData A') j outside α).2 x
    · have childEarly : (PacketLabel.child j α 0).1.val ≤ (stableLeadNode A').val := by
        change j.val + 1 ≤ (stableLeadNode A').val
        omega
      have parentEarly : (⟨j.castSucc,α⟩ : PacketLabel S.scaleCount).1.val ≤ (stableLeadNode A').val := le_of_not_gt late
      unfold stableRawFun
      rw [ite_eq_right (childRoot α),ite_eq_right childPresent,dite_eq_right childLast,ite_eq_left childEarly]
      by_cases positive : 0 < j.val
      · rw [ite_eq_right (parentRoot positive),ite_eq_right (parentPresent positive),dite_eq_right parentLast,
          ite_eq_left parentEarly]
      · rw [ite_eq_left (show (j.castSucc : Fin (S.scaleCount + 1)) = 0 from Fin.ext (Nat.eq_zero_of_not_pos positive))]
  · have late : (stableLeadNode A').val < j.val := by
      have bound := (stableLeadNode A').isLt
      omega
    have present := parentPresent ((Nat.zero_le _).trans_lt late)
    obtain ⟨Λ,domainΛ,valueΛ⟩ := exists_leaf_on_room (k := S.freeCount) (sign := sign) (j := j)
      ((stableJet X C fit A' word).coefficient sign) (stablePlanRoom X C fit A' word) (isOpen_stablePlanRoom X C fit A' word)
      (germ_mem_stablePlanRoom X C fit A' word) (isOpen_stableBoxRoom size (stableChartData A'))
      (germ_mem_stableBoxRoom size fit (stableChartData A')) (stableLeafValue X C word A')
      (fun ν => by
        obtain ⟨r,M,positive,_,ball⟩ := stableLeafValue_ball_bound X C word A' ν
        exact fun w hw => (ball w hw).1 w (Metric.mem_ball_self positive))
      (fun W β last named w hw => (stableCoefficient_eq_leafValue X C fit A' word W sign β last named hw).2) final α
    refine ⟨Λ,domainΛ.ge,fun r x hx _ => ?_⟩
    have inside : x ∈ stablePrefixDomain X C word (stableChartData A') j.val := by
      have parentRaw := stableCore_raw_late_prefix X fit A' word sign j α late
      unfold stablePrefixRaw at parentRaw
      rw [ite_eq_right present,
        dite_eq_right (show ¬ (⟨j.castSucc,α⟩ : PacketLabel S.scaleCount).1.val ≤ _ from not_le_of_gt late)] at parentRaw
      have read : ∀ (r : ((stableCore X C fit A' word).raw sign ⟨j.castSucc,α⟩).Representative) x,
          x ∈ ((stableCore X C fit A' word).raw sign ⟨j.castSucc,α⟩).domain r →
            x ∈ stablePrefixDomain X C word (stableChartData A') j.val := by
        rw [parentRaw]
        exact fun _ _ h => h
      exact read r x hx
    obtain ⟨domain,values⟩ := stablePrefix_snoc_zero_of_unused X word R (stableChartData A') j outside α
    have lastValue (d : ℕ) (bound : d ≤ S.scaleCount) (top : d = S.scaleCount) (γ : Space d)
        (y : ComplexSpace (S.ordinaryCount + S.freeCount)) (hy : y ∈ stablePrefixDomain X C word (stableChartData A') d) :
        stablePrefixValue X C word (stableChartData A') d bound γ y =
          stableLeafValue X C word A' (fun l => γ (Fin.cast top.symm l)) (complexOrdinaryPart y) := by
      subst d
      exact stablePrefixValue_last_eq_leafValue X C word A' γ y hy
    refine (stableCore_raw_value X C fit A' word sign _ r x).trans ?_
    rw [late_parent sign α late present,← congrFun values x,valueΛ,
      lastValue (j.val + 1) j.isLt final (Fin.snoc α 0) x (domain.symm ▸ inside),
      ← terminalExponent_zero_child j α (Fin.ext final)]
    rfl

end Stable

#print axioms layer_unusedFamily
#print axioms stable_unusedFamily

end Hilbert16.CleanRoom.Refinement
