import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.Pending.DerivForwardFamilies
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardProbes
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponseInput
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.PacketCalculus.RaisedOverlay
/-! # Aimed families on monotone derivative plans

Source: 03-separation.tex:91–112,1146–1166,1288–1299,1335–1374;
04-calculus.tex:46–77,245–313,704–790.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- A test weakened at its own cut has unchanged rooms and ordinary data. -/
private theorem sameCut_test {Q : PacketRequest m n k b} (T : PacketTest F n b Q) :
    T.weaken Q.refines_refl = T := by
  have geom := derivativeOverlay_geometry T Q.refines_refl rfl
  cases T
  dsimp only [PacketTest.weaken]
  congr 1

private theorem sameCut_family {Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b Q ι) : A.weaken Q.refines_refl rfl = A := by
  have tests : (fun i => (A.test i).weaken Q.refines_refl) = A.test :=
    funext fun i => sameCut_test (A.test i)
  cases A
  dsimp only [ControlledPacketTests.weaken]
  congr 1

/-- Aimed derivative tests and their original selected source at the base
request of the derivative plan. Retyping the derivative family gives the
original source tests, with the original histories and band lifts.
Source: 03-separation.tex:1148–1166,1335–1374; 04-calculus.tex:245–313,704–790. -/
theorem deriv_aimed_with_source (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets K.core (derivativeMonotonePlan D K R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ)
      (S' : SelectedHistoryFamily (derivativeMonotoneAvailability D K reads hcover)
        D.uniform_forward_anchors.rateConstant (derivativeMonotonePlan D K R).working),
      StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧ Filter.Tendsto lead Filter.atTop Filter.atTop ∧
      (∀ q, (S'.family.test q).path.anchor = (S'.family.test q).workingAnchor) ∧
      (∀ q, (S'.family.test q).input (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (S'.evaluation q).lift true K.core.firstBand = T.lift (σ q)) ∧
      S'.SlowStrips ∧ (∀ q z, OrdinaryConstraint b M ((S'.family.test q).ordinary.value z)) ∧
      D.uniform_forward_anchors.TransportCertificate
        (V' := derivativeMonotoneAvailability D K reads hcover) DerivativeMonotoneHistory.baseHistory
        D.uniform_forward_anchors.rateConstant (derivativeMonotoneGrowthBound D K) _ S' ∧
      S'.GrowthAt R (derivativeMonotoneGrowthBound D K) ∧
      S'.SlowValueOffsetProfile (fun q i => T.point (σ q) (Fin.castAdd k i))
        (fun q => (S'.family.test q).workingAnchor + lead q) ∧
      ∃ source : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant
          (D.plan (derivativeMonotoneBaseRequest D K R)).working,
        D.uniform_forward_anchors.certified _ source ∧
        derivativeMonotoneBaseFamily D K R S'.family = source.family ∧
        (∀ q, (S'.history q).baseHistory = source.history q) ∧
        ∀ q, (S'.evaluation q).lift = (source.evaluation q).lift := by
  let base := derivativeMonotoneBaseRequest D K R
  let Q := (D.plan base).working
  have hsmallPlan : ((derivativeMonotonePlan D K R).working).ordinary.smaller ⊆ Q.ordinary.smaller := by
    unfold derivativeMonotonePlan overlayBasePlan
    rfl
  let Told := PacketTargets.ofRestrictionSmaller K.restriction hsmallPlan T
  have hTold : ∀ q, OrdinaryConstraint b M (fun j => (Told.point q (Fin.castAdd k j) : ℂ)) := by
    intro q
    simpa [Told, PacketTargets.ofRestrictionSmaller] using hT q
  obtain ⟨σ, lead, S₀, hσ, hlead0, hlead, hanchors, hinput, hlift, hslow, hsub, hcert, hgrowth,
      hVOP⟩ := D.uniform_forward_anchors.forward_families.aimed p M base Told hTold
  have hpr : (K.evaluationMap.prepare (derivativeMonotoneRaised D K R)).Refines Q := by
    rw [derivativeMonotoneRaisedPrep_eq]
    exact (D.plan base).refines
  have hjo : Q.retainedJoins = R.retainedJoins := by
    rw [D.availability.initial_joins]
    change (K.evaluationMap.prepare (derivativeMonotoneSrc K R)).retainedJoins = R.retainedJoins
    have hjoins0 := (derivativeMonotonePrepared_controlsLoose K R).retainedJoins
    rw [← derivativeMonotoneSrc] at hjoins0
    exact hjoins0
  have hside : K.evaluationMap.sideNeed (derivativeMonotoneRaised D K R)
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K R))) ≤
      (derivativeMonotoneRaised D K R).minimumSideWeight := by
    change K.evaluationMap.sideNeed ((derivativeMonotoneSrc K R).raiseSideWeight _) _ ≤
      max (derivativeMonotoneSrc K R).minimumSideWeight (derivativeMonotoneRaise D K R)
    rw [K.evaluationMap.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  have hshape : base.SameGrowthShape (K.evaluationMap.prepare (derivativeMonotoneSrc K R)) := by
    unfold derivativeMonotoneBaseRequest at base
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hshapeR : (K.evaluationMap.prepare (derivativeMonotoneRaised D K R)).SameGrowthShape
      (K.evaluationMap.prepare (derivativeMonotoneSrc K R)) := by
    rw [derivativeMonotoneRaisedPrep_eq]
    exact hshape
  have hconst := D.uniform_forward_anchors.growthBound_sameShape _ _ hshapeR
  have hGEp : (K.evaluationMap.prepare (derivativeMonotoneRaised D K R)).GrowthExtension base := by
    rw [derivativeMonotoneRaisedPrep_eq]
    exact PacketRequest.GrowthExtension.refl _
  have hgrF : PacketLabelGrowth S₀.family S₀.evaluation
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K R))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K R))) := by
    rw [← hconst]
    exact (hgrowth _ hGEp).1
  have hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₀.history q)).family
      (D.availability.state (S₀.history q)).evaluation
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K R))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K R))) := by
    intro q
    rw [← hconst]
    exact (hgrowth _ hGEp).2 q
  let S' := derivFamilyOf D K reads hcover S₀ hpr hjo hgr hgrF hside
  have hitems := derivRaised_item_superset D K R
  have hImg : S₀.ImageAlong DerivativeMonotoneHistory.baseHistory S' :=
    ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩
  refine ⟨σ, lead, S', hσ, hlead0, hlead, ?_, ?_, ?_, hslow, hsub, ?_, ?_, ?_,
    S₀, hcert, ?_, fun _ => rfl, ?_⟩
  · intro q
    calc (S'.family.test q).path.anchor = (S₀.family.test q).path.anchor := rfl
      _ = (S₀.family.test q).workingAnchor := hanchors q
      _ = (S'.family.test q).workingAnchor := rfl
  · intro q
    have hIn := PacketTest.weaken_input (S₀.family.test q)
      (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivativeMonotoneRaised D K R)).trans hpr))
    calc (S'.family.test q).input (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ)
        = (S₀.family.test q).input (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ) :=
          congrFun hIn _
      _ = (S₀.family.test q).input (((S₀.family.test q).workingAnchor + lead q : ℝ) : ℂ) := rfl
      _ = fun j => (Told.point (σ q) j : ℂ) := hinput q
      _ = fun j => (T.point (σ q) j : ℂ) := by simp [Told, PacketTargets.ofRestrictionSmaller]
  · intro q
    have hband : K.core.firstBand = C.firstBand :=
      Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
    calc (S'.evaluation q).lift true K.core.firstBand
        = (K.evaluationMap.evaluateOverlay hpr (S₀.evaluation q)).lift true K.core.firstBand := rfl
      _ = (S₀.evaluation q).lift true K.core.firstBand := by
          rw [K.evaluationMap.evaluateOverlay_lift hpr (S₀.evaluation q)]
      _ = (S₀.evaluation q).lift true C.firstBand := by rw [hband]
      _ = Told.lift (σ q) := hlift q
      _ = T.lift (σ q) := by simp [Told, PacketTargets.ofRestrictionSmaller]
  · exact ⟨⟨Q, S₀, hImg, hcert⟩, fun L hL => by
      rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
      exact derivOverlay_labelGrowth D K S₀ hpr hGEp hgrowth hl hu ht hd⟩
  · intro L hL
    rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
    exact ⟨derivOverlay_labelGrowth D K S₀ hpr hGEp hgrowth
        (hl.trans hitems.1) (fun u huU => hitems.2.1 u (hu u huU))
        (fun tr htr => hitems.2.2.1 tr (ht tr htr)) (hd.trans hitems.2.2.2),
      fun q => derivHistory_state_growth D K (S'.history q) hGEp
        (fun L' hL' => (hgrowth L' hL').2 q)
        (hl.trans hitems.1) (fun u huU => hitems.2.1 u (hu u huU))
        (fun tr htr => hitems.2.2.1 tr (ht tr htr)) (hd.trans hitems.2.2.2)⟩
  · have hOv := (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr))
    have rooms (q : ℕ) (sign : Bool) (j : Fin m) :
        (S'.family.test q).geometry.room sign j = (S₀.family.test q).geometry.room sign j :=
      (S₀.family.test q).weaken_room_of_backstep hOv rfl sign j
    have starts (q : ℕ) : (S'.family.test q).geometry.commonStart =
        (S₀.family.test q).geometry.commonStart :=
      (S₀.family.test q).weaken_commonStart_of_backstep hOv rfl
    unfold SelectedHistoryFamily.SlowValueOffsetProfile
    simp only [rooms, starts]
    exact hVOP
  · exact sameCut_family S₀.family
  · intro q
    exact K.evaluationMap.evaluateOverlay_lift hpr (S₀.evaluation q)

/-- Aimed slow families of the derivative packet, with the label growth of the requests they are
selected for. Source: 03-separation.tex:1148–1166,1335–1374; 04-calculus.tex:704–790. -/
theorem deriv_aimed (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) :
    CertifiedAimedGrowthClause (derivativeMonotoneAvailability D K reads hcover)
      D.uniform_forward_anchors.rateConstant (derivativeMonotoneGrowthBound D K)
      (D.uniform_forward_anchors.TransportCertificate (V' := derivativeMonotoneAvailability D K reads hcover)
        DerivativeMonotoneHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivativeMonotoneGrowthBound D K)) := by
  intro p M R T hT
  obtain ⟨σ, lead, A, mono, lead_nonneg, far, anchor, input, lifts, slow, constraint, cert, growth,
    profile, _⟩ := deriv_aimed_with_source D K reads hcover p M R T hT
  exact ⟨σ, lead, A, mono, lead_nonneg, far, anchor, input, lifts, slow, constraint, cert, growth, profile⟩

#print axioms deriv_aimed_with_source
#print axioms deriv_aimed

end Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward
