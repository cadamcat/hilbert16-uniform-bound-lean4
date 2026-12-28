import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneSourceData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RawSaturation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Simultaneous source admission on monotone derivative plans

Source: 03-separation.tex:91–112; 04-calculus.tex:93–127,223–241,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Admission retains one full admitted source for all raw, background raw
and cutoff samples, with literal tests and matching determinations.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeMonotoneSourceRestrictedData_fullEvaluationRooms (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K) (V : RoomComplexPathSupply C D) :
    DatumEvaluationRooms K.core (derivativeMonotoneSourceRestrictedData D K reads hcover hbg hcut) where
  accepts R ι A E :=
    ∃ (sourceA : ControlledPacketTests F b (D.plan (derivativeMonotoneBaseRequest D K R)).working ι)
      (sourceE : ∀ i, PacketEvaluation C (sourceA.test i)),
      V.evaluations.accepts (derivativeMonotoneBaseRequest D K R) ι sourceA sourceE ∧
      A = sourceA.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines _).trans (derivativeMonotoneForward_refines D K R))) rfl ∧
      (∀ i, (E i).lift = (sourceE i).lift) ∧
      (∀ i, (E i).terminalLift = (sourceE i).terminalLift) ∧
      (∀ i sign α, (E i).domain sign α ⊆ (sourceE i).domain sign α) ∧
      (∀ i l sign α, (E i).backgroundRawDomain l sign α ⊆
        (sourceE i).backgroundRawDomain l sign α) ∧
      ∀ i c, (E i).cutoffDomain c ⊆ (sourceE i).cutoffDomain (cast K.cutoffType c) ∧
        ((E i).cutoff c).lift = ((sourceE i).cutoff (cast K.cutoffType c)).lift

/-- Raw extension followed by source intersection preserves full admission.
Every cutoff evaluation and its domain stay fixed.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeMonotoneSourceRestrictedData_fullEvaluationRooms_saturate (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K) (V : RoomComplexPathSupply C D)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((derivativeMonotoneSourceRestrictedData D K reads hcover hbg hcut).plan R).working ι)
    (E : ∀ i, PacketEvaluation K.core (A.test i))
    (h : (derivativeMonotoneSourceRestrictedData_fullEvaluationRooms D K reads hcover hbg hcut V).accepts R ι A E) :
    ∃ E' : ∀ i, PacketEvaluation K.core (A.test i),
      (derivativeMonotoneSourceRestrictedData_fullEvaluationRooms D K reads hcover hbg hcut V).accepts R ι A E' ∧
      (∀ i (a : PacketAtom K.core), (a.evaluation (E' i)).lift = (a.evaluation (E i)).lift) ∧
      (∀ i c, (E' i).cutoffDomain c = (E i).cutoffDomain c ∧
        HEq ((E' i).cutoff c) ((E i).cutoff c)) ∧
      (∀ i sign α z, z ∈ (E i).domain sign α →
        z ∈ (A.test i).ordinary.domain ∩ (A.test i).path.domain →
        z ∈ (E' i).domain sign α) ∧
      ∀ i l sign α z, z ∈ (E i).backgroundRawDomain l sign α →
        z ∈ (A.test i).ordinary.domain ∩ (A.test i).path.domain →
        z ∈ (E' i).backgroundRawDomain l sign α := by
  obtain ⟨sourceA, sourceE, hsource, hfamily, hlift, hterminal, hraw, hback, hcutoff⟩ := h
  subst A
  let hO := PacketRequest.overlay_refines_right
    ((K.evaluationMap.refines _).trans (derivativeMonotoneForward_refines D K R))
  let E' := fun i => derivativeSourceRawSaturation hO (sourceE i) (E i)
  refine ⟨E', ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨sourceA, sourceE, hsource, rfl, hlift, hterminal,
      (fun _ _ _ => Set.inter_subset_right),
      (fun _ _ _ _ => Set.inter_subset_right), hcutoff⟩
  · intro i a
    exact (derivativeSourceIntersection_atom_lift hO (sourceE i)
      (derivativeRawSaturatedEvaluation (E i)) a).trans
        (derivativeRawSaturatedEvaluation_atom_lift (E i) a)
  · exact fun i c => ⟨rfl, HEq.rfl⟩
  · intro i sign α z hz hb
    exact derivativeSourceRawSaturation_raw_sample hO (sourceE i) (E i) (E i)
      sign α hz rfl rfl hb (hraw i sign α hz)
  · intro i l sign α z hz hb
    exact derivativeSourceRawSaturation_background_sample hO (sourceE i) (E i) (E i)
      l sign α hz rfl rfl hb (hback i l sign α hz)

/-- One admitted source simultaneously contains all atom samples and retains
all their determinations. The source is chosen before any atom or point.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeMonotoneFullAdmission_source_atoms (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K) (V : RoomComplexPathSupply C D)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((derivativeMonotoneSourceRestrictedData D K reads hcover hbg hcut).plan R).working ι)
    (E : ∀ i, PacketEvaluation K.core (A.test i))
    (h : (derivativeMonotoneSourceRestrictedData_fullEvaluationRooms D K reads hcover hbg hcut V).accepts R ι A E) :
    ∃ (sourceA : ControlledPacketTests F b (D.plan (derivativeMonotoneBaseRequest D K R)).working ι)
      (sourceE : ∀ i, PacketEvaluation C (sourceA.test i)),
      V.evaluations.accepts (derivativeMonotoneBaseRequest D K R) ι sourceA sourceE ∧
      A = sourceA.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines _).trans (derivativeMonotoneForward_refines D K R))) rfl ∧
      ∀ i (a : PacketAtom K.core),
        a.domain (E i) ⊆ (derivativeSourceAtom K a).domain (sourceE i) ∧
        (a.evaluation (E i)).lift = ((derivativeSourceAtom K a).evaluation (sourceE i)).lift := by
  obtain ⟨sourceA, sourceE, hs, hf, hlift, hterminal, hraw, hback, hcutoff⟩ := h
  subst A
  refine ⟨sourceA, sourceE, hs, rfl, ?_⟩
  intro i a
  let hO := PacketRequest.overlay_refines_right
    ((K.evaluationMap.refines _).trans (derivativeMonotoneForward_refines D K R))
  exact ⟨derivativeSourceAtom_domain K hO (sourceE i) (E i) (hraw i) (hback i)
      (fun c => (hcutoff i c).1) a,
    derivativeSourceAtom_lift K hO (sourceE i) (E i) (hlift i) (hterminal i)
      (fun c => (hcutoff i c).2) a⟩

end Hilbert16.InversePackets.DatumEstimates
