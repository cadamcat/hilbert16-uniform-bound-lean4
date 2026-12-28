import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardStates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
/-! # Successor transport for selected derivative families

Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Overlay transport preserves exact member states. -/
theorem derivFamilyOf_exact (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    {rate : ℝ} {r Q : PacketRequest m n k b}
    (S₂ : SelectedHistoryFamily D.availability rate Q)
    (hpr : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r)).Refines Q)
    (hjo : Q.retainedJoins = r.retainedJoins)
    (hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₂.history q)).family
      (D.availability.state (S₂.history q)).evaluation
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K r))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r))))
    (hgrF : PacketLabelGrowth S₂.family S₂.evaluation (K.evaluationMap.prepare (derivativeMonotoneRaised D K r))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r))))
    (hside : K.evaluationMap.sideNeed (derivativeMonotoneRaised D K r)
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r))) ≤
      (derivativeMonotoneRaised D K r).minimumSideWeight)
    (hExact₂ : S₂.Exact) : (derivFamilyOf D K reads hcover S₂ hpr hjo hgr hgrF hside).Exact := by
  let S' := derivFamilyOf D K reads hcover S₂ hpr hjo hgr hgrF hside
  intro q
  obtain ⟨B, hB⟩ := hExact₂ q
  have hr := S'.request q
  have hf : HEq ((derivativeMonotoneAvailability D K reads hcover).state (S'.history q)).family
      (S'.family.reindex (fun _ : Unit => q)) :=
    derivFamily_heq_of_base D K (D.availability.state (S₂.history q)) S₂.family
      S₂.evaluation q B hB hpr (S'.history q).prep_refines
  have he : HEq ((derivativeMonotoneAvailability D K reads hcover).state (S'.history q)).evaluation
      (fun _ : Unit => S'.evaluation q) :=
    derivEval_heq_of_base D K (D.availability.state (S₂.history q)) S₂.family S₂.evaluation q
      B hB hpr (S'.history q).prep_refines
  exact packetPathState_exact_of_heq _ _ _ hr hf he

/-- A base successor gives a successor on the same derivative paths, anchors,
lifts, good contours and retained collars. -/
theorem derivFamilyOf_successor (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    {rate : ℝ} {R R₀ r'' Q : PacketRequest m n k b}
    (H : SelectedHistoryFamily (derivativeMonotoneAvailability D K reads hcover) rate R)
    (H₀ : SelectedHistoryFamily D.availability rate R₀)
    (hImage : H₀.ImageAlong DerivativeMonotoneHistory.baseHistory H)
    (hJoins : R.retainedJoins = R₀.retainedJoins)
    (S₂ : SelectedHistoryFamily D.availability rate Q)
    (hpr : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r'')).Refines Q)
    (hjo : Q.retainedJoins = r''.retainedJoins)
    (hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₂.history q)).family
      (D.availability.state (S₂.history q)).evaluation
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K r''))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r''))))
    (hgrF : PacketLabelGrowth S₂.family S₂.evaluation (K.evaluationMap.prepare (derivativeMonotoneRaised D K r''))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r''))))
    (hside : K.evaluationMap.sideNeed (derivativeMonotoneRaised D K r'')
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r''))) ≤
      (derivativeMonotoneRaised D K r'').minimumSideWeight)
    (shift : ℝ) (hSucc₂ : H₀.Successor shift S₂) :
    H.Successor shift (derivFamilyOf D K reads hcover S₂ hpr hjo hgr hgrF hside) := by
  let S := H
  let S₀ := H₀
  let S' := derivFamilyOf D K reads hcover S₂ hpr hjo hgr hgrF hside
  intro q
  have hbase : (S.history q).baseHistory = S₀.history q := hImage.1 q
  have hRbase : (D.availability.state (S.history q).baseHistory).request = R₀ := by
    rw [hbase]; exact S₀.request q
  have hTbase : HEq ((D.availability.state (S.history q).baseHistory).family.test ())
      (S₀.family.test q) := by
    rw [hbase]; exact S₀.tests q
  have hcastBase := cast_family_test
    ((D.availability.state (S.history q).baseHistory).family) (S₀.family.test q) hRbase hTbase
  have hpathBase := cast_family_samePath
    ((D.availability.state (S.history q).baseHistory).family) hRbase
  have hanchorBase := cast_family_anchor
    ((D.availability.state (S.history q).baseHistory).family) hRbase
  have hRS : ((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).request = R := S.request q
  have hTS : HEq (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family.test ())
      (S.family.test q) := S.tests q
  have hcastS := cast_family_test
    (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family) (S.family.test q) hRS hTS
  have hpathS := cast_family_samePath
    (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family) hRS
  have hanchorS := cast_family_anchor
    (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family) hRS
  have hpathBase' : SamePacketPath
      ((D.availability.state (S.history q).baseHistory).family.test ())
      (S₀.family.test q) := by
    rw [hcastBase] at hpathBase
    exact hpathBase
  have hpathS' : SamePacketPath (S.family.test q)
      (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family.test ()) := by
    have h1 := hpathS
    rw [hcastS] at h1
    exact samePacketPath_symm h1
  refine ⟨samePacketPath_trans hpathS' (SamePacketPath.weaken
    (PacketRequest.overlay_refines_right
      ((K.evaluationMap.refines (derivativeMonotoneRaised D K (S.history q).request)).trans
        (S.history q).prep_refines))
    (PacketRequest.overlay_refines_right
      ((K.evaluationMap.refines (derivativeMonotoneRaised D K r'')).trans hpr))
    (samePacketPath_trans hpathBase' (hSucc₂ q).1)), ?_, ?_, ?_⟩
  · calc
      (S'.family.test q).workingAnchor = (S₂.family.test q).workingAnchor := rfl
      _ = (S₀.family.test q).workingAnchor + shift := (hSucc₂ q).2.1
      _ = ((hRbase ▸ (D.availability.state (S.history q).baseHistory).family).test ()).workingAnchor
          + shift := by rw [← hcastBase]
      _ = ((D.availability.state (S.history q).baseHistory).family.test ()).workingAnchor
          + shift := by rw [← hanchorBase]
      _ = (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family.test ()).workingAnchor
          + shift := by rw [← derivState_anchor D K reads hcover (S.history q)]
      _ = ((hRS ▸ ((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family).test ()).workingAnchor
          + shift := by rw [hanchorS]
      _ = (S.family.test q).workingAnchor + shift := by rw [hcastS]
  · calc
      (S'.evaluation q).lift = (S₂.evaluation q).lift :=
        K.evaluationMap.evaluateOverlay_lift _ _
      _ = (S₀.evaluation q).lift := (hSucc₂ q).2.2.1
      _ = ((D.availability.state (S₀.history q)).evaluation ()).lift := (S₀.lifts q).symm
      _ = (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).evaluation ()).lift := by
        rw [← hbase]
        exact (K.evaluationMap.evaluateOverlay_lift _ _).symm
      _ = (S.evaluation q).lift := S.lifts q
  · intro sign j hj
    have hj0 : j ∈ R₀.retainedJoins := by
      rwa [hJoins] at hj
    rcases (hSucc₂ q).2.2.2 sign j hj0 with ⟨heps, hgood, hcollar⟩
    have hepsS : (S.family.test q).geometry.epsilon j = (S₀.family.test q).geometry.epsilon j := by
      rw [← hcastS, ← cast_family_epsilon
        (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family) hRS j,
        derivState_epsilon D K reads hcover (S.history q) j,
        cast_family_epsilon ((D.availability.state (S.history q).baseHistory).family) hRbase j,
        hcastBase]
    have hstartS : ((S.family.test q).geometry.room sign j).start =
        ((S₀.family.test q).geometry.room sign j).start := by
      rw [← hcastS, ← cast_family_start
        (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family) hRS sign j,
        derivState_start D K reads hcover (S.history q) sign j,
        cast_family_start ((D.availability.state (S.history q).baseHistory).family) hRbase sign j,
        hcastBase]
    have hgoodS : ∀ u, ((S.family.test q).geometry.room sign j).good u =
        ((S₀.family.test q).geometry.room sign j).good u := by
      intro u
      rw [← hcastS, ← cast_family_good
        (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family) hRS sign j u,
        derivState_good D K reads hcover (S.history q) sign j u,
        cast_family_good ((D.availability.state (S.history q).baseHistory).family) hRbase sign j u,
        hcastBase]
    have hcollarS : ((S.family.test q).geometry.room sign j).collar =
        ((S₀.family.test q).geometry.room sign j).collar := by
      rw [← hcastS, ← cast_family_collar
        (((derivativeMonotoneAvailability D K reads hcover).state (S.history q)).family) hRS sign j,
        derivState_collar D K reads hcover (S.history q) sign j,
        cast_family_collar ((D.availability.state (S.history q).baseHistory).family) hRbase sign j,
        hcastBase]
    have nextRoom : (S'.family.test q).geometry.room sign j =
        (S₂.family.test q).geometry.room sign j :=
      (S₂.family.test q).weaken_room_of_backstep
        (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr)) rfl sign j
    refine ⟨?_, ?_, ?_⟩
    · rw [show (S'.family.test q).geometry.epsilon j = (S₂.family.test q).geometry.epsilon j from rfl,
        hepsS]
      exact heps
    · intro u huS' huS
      have hu2 : ((S₂.family.test q).geometry.room sign j).start < u := by
        rwa [nextRoom] at huS'
      have hu0 : ((S₀.family.test q).geometry.room sign j).start < u := by
        rwa [hstartS] at huS
      have hEq := hgood u hu2 hu0
      rw [show ((S'.family.test q).geometry.room sign j).good u =
          ((S₂.family.test q).geometry.room sign j).good u from rfl, hgoodS]
      exact hEq
    · intro z hz hstart
      have hz2 : z ∈ ((S₂.family.test q).geometry.room sign j).collar := by
        rwa [nextRoom] at hz
      have hs0 : ((S₀.family.test q).geometry.room sign j).start < z.re := by
        rwa [hstartS] at hstart
      rw [hcollarS]
      exact hcollar z hz2 hs0

end Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward
