import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-! # Additive request plans and frame overlays -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Two finite requests agreeing in every field (the proof fields are irrelevant) are equal. -/
private theorem packetRequest_eq_of_fields {A B : PacketRequest m n k b}
    (h1 : A.labels = B.labels) (h2 : A.retainedJoins = B.retainedJoins)
    (h3 : A.domainUses = B.domainUses) (h4 : A.minimumSideWeight = B.minimumSideWeight)
    (h5 : A.maximumJoinEpsilon = B.maximumJoinEpsilon) (h6 : A.derivatives = B.derivatives)
    (h7 : A.transitions = B.transitions) (h8 : A.normalizations = B.normalizations)
    (h9 : A.jetOrder = B.jetOrder) (h10 : A.taylorOrder = B.taylorOrder)
    (h11 : A.backstep = B.backstep) (h12 : A.angularBufferPowers = B.angularBufferPowers)
    (h13 : A.safeIntervalLength = B.safeIntervalLength)
    (h14 : A.collarWindowConstant = B.collarWindowConstant) (h15 : A.ordinary = B.ordinary)
    (h16 : A.ordinaryDomainRequirements = B.ordinaryDomainRequirements) :
    A = B := by
  cases A
  cases B
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rfl

/-- The additive plan room depends on a request only through its domain uses and labels. -/
private theorem additivePlanRoom_congr (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {E : FlagChartExtension D} (Y : AdditiveChartData G E) {W₁ W₂ : PacketRequest m n k b}
    (hd : W₁.domainUses = W₂.domainUses) (hl : W₁.labels = W₂.labels) :
    additivePlanRoom hmodel X G word Y (additivePrefixData_mk hmodel X G word) W₁ =
      additivePlanRoom hmodel X G word Y (additivePrefixData_mk hmodel X G word) W₂ := by
  unfold additivePlanRoom leafComponentRoom_local
  rw [hd, hl]
  rfl

/-- The additive prefix side weight depends on a request only through its transitions and
derivative words. -/
private theorem additivePrefixSideWeight_congr (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {W₁ W₂ : PacketRequest m n k b}
    (ht : W₁.transitions = W₂.transitions) (hv : W₁.derivatives = W₂.derivatives) :
    additivePrefixSideWeight hmodel X G word W₁ = additivePrefixSideWeight hmodel X G word W₂ := by
  unfold additivePrefixSideWeight additivePrefixBudgetSideWeight additivePrefixTransitionSideWeight
    maxTransitionBudget_local
    maxPrefixMass_local maxDerivativeLength_local
  rw [ht, hv]

/-- The frame overlay of a plan built from a room and a side weight that depend only on the
finite demands: the working request of the refined plan is the frame overlay of the working
request of the original plan. The refinement gives the side weight bound and the room inclusion. -/
private theorem frameOverlay_plan_generic {Tag : Type} (C : PacketCore Tag F n b)
    (room : PacketRequest m n k b → Set (ComplexSpace n))
    (w : PacketRequest m n k b → ℝ)
    (hopen : ∀ W, IsOpen (room W)) (hgerm : ∀ W, (fun j => (b j : ℂ)) ∈ room W)
    (hroom : ∀ W₁ W₂ : PacketRequest m n k b, W₁.domainUses = W₂.domainUses →
      W₁.labels = W₂.labels → room W₁ = room W₂)
    (hw : ∀ W₁ W₂ : PacketRequest m n k b, W₁.transitions = W₂.transitions →
      W₁.derivatives = W₂.derivatives → w W₁ = w W₂)
    (R O : PacketRequest m n k b)
    (hO : (fitPlanRoom (buildInitialPlan_local C R) (room (buildInitialPlan_local C R).working)
      (hopen _) (hgerm _) (w (buildInitialPlan_local C R).working)).working.Refines O) :
    (fitPlanRoom (buildInitialPlan_local C (R.frameOverlay O))
      (room (buildInitialPlan_local C (R.frameOverlay O)).working) (hopen _) (hgerm _)
      (w (buildInitialPlan_local C (R.frameOverlay O)).working)).working =
    (fitPlanRoom (buildInitialPlan_local C R) (room (buildInitialPlan_local C R).working)
      (hopen _) (hgerm _) (w (buildInitialPlan_local C R).working)).working.frameOverlay O := by
  obtain ⟨-, -, -, -, hsw, -, -, -, -, -, -, -, hlarge, -⟩ := hO
  have hl : (buildInitialPlan_local C (R.frameOverlay O)).working.labels =
      (buildInitialPlan_local C R).working.labels := rfl
  have hd : (buildInitialPlan_local C (R.frameOverlay O)).working.domainUses =
      (buildInitialPlan_local C R).working.domainUses := rfl
  have ht : (buildInitialPlan_local C (R.frameOverlay O)).working.transitions =
      (buildInitialPlan_local C R).working.transitions := rfl
  have hv : (buildInitialPlan_local C (R.frameOverlay O)).working.derivatives =
      (buildInitialPlan_local C R).working.derivatives := rfl
  have hU := hroom _ _ hd hl
  have hW := hw _ _ ht hv
  have hwR : w (buildInitialPlan_local C R).working ≤ O.minimumSideWeight :=
    (fitPlanRoom_sideWeight (buildInitialPlan_local C R) (room (buildInitialPlan_local C R).working)
      (hopen _) (hgerm _) (w (buildInitialPlan_local C R).working)).trans hsw
  have hwO : w (buildInitialPlan_local C (R.frameOverlay O)).working ≤ O.minimumSideWeight :=
    hW.le.trans hwR
  have hkeep : RoomKeepable C (R.frameOverlay O)
      (room (buildInitialPlan_local C (R.frameOverlay O)).working) := by
    rw [hU]
    unfold RoomKeepable
    refine ⟨hlarge.trans (fitPlanRoom_inside (buildInitialPlan_local C R)
      (room (buildInitialPlan_local C R).working) (hopen _) (hgerm _)), fun t ht' => ?_⟩
    exact fitPlanRoom_source (buildInitialPlan_local C R) (room (buildInitialPlan_local C R).working)
      (hopen _) (hgerm _) (fun t ht => buildInitialPlan_local_ordinary_source C R t ht) t
      (hlarge ht')
  have hLord : (fitPlanRoom (buildInitialPlan_local C (R.frameOverlay O))
      (room (buildInitialPlan_local C (R.frameOverlay O)).working) (hopen _) (hgerm _)
      (w (buildInitialPlan_local C (R.frameOverlay O)).working)).working.ordinary =
      (R.frameOverlay O).ordinary :=
    fitPlanRoom_keeps (buildInitialPlan_local C (R.frameOverlay O))
      (room (buildInitialPlan_local C (R.frameOverlay O)).working) (hopen _) (hgerm _) hkeep
  apply packetRequest_eq_of_fields
  · exact hl
  · rfl
  · exact hd
  · exact max_eq_left hwO
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hLord
  · rfl

/-- Re-planning the original finite demands with the controls of a refined request gives the
frame overlay of its original plan. Unfold `additivePrefixPlan`, `additiveRequestPlan`,
`buildInitialPlan_local`, `fitPlanRoom`, and `PacketRequest.frameOverlay`: the initial labels and
uses depend only on the original labels, uses and transitions. The plan room and side-weight
function depend only on those demands and derivative words. The refined ordinary room lies in
the original fitted room, so `RoomKeepable` holds and `fitRoom_of_keepable` retains it. The new
side-weight maximum equals the refined side weight by the refinement inequality. All remaining
fields are unchanged; use `PacketRequest` extensionality and proof irrelevance.
Source: `03-separation.tex:91–112`; `04-calculus.tex:59–77,101–109`. -/
theorem additivePrefixPlan_frameOverlay (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O) :
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word)
      (R.frameOverlay O)).working =
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.frameOverlay O := by
  exact frameOverlay_plan_generic
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G))
    (fun W => additivePlanRoom hmodel X G word (additiveChartData G)
      (additivePrefixData_mk hmodel X G word) W)
    (fun W => additivePrefixSideWeight hmodel X G word W)
    (fun W => isOpen_additivePlanRoom hmodel X G word (additiveChartData G)
      (additivePrefixData_mk hmodel X G word) W)
    (fun W => germ_mem_additivePlanRoom hmodel X G word (additiveChartData G)
      (additivePrefixData_mk hmodel X G word) W)
    (fun _ _ hd hl => additivePlanRoom_congr hmodel X G word (additiveChartData G) hd hl)
    (fun _ _ ht hv => additivePrefixSideWeight_congr hmodel X G word ht hv) R O hO

end Hilbert16.AdditiveA
