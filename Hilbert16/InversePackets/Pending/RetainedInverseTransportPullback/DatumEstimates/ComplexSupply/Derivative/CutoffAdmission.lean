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
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RawSaturation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceRestrictedData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Admission retaining every cutoff source

Source: 04-calculus.tex:93–109,223–241,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The full forward evaluation retains the actual source cutoff domains
and determinations under its request weakening. -/
theorem derivativeForward_cutoff_source (K : DerivativeConstruction C S slot)
    (hcut : DerivativeCutoffSources K)
    {R O : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (c : K.core.Cutoff) :
    (K.evaluationMap.evaluateOverlay h E).cutoffDomain c =
        E.cutoffDomain (cast K.cutoffType c) ∧
      ((K.evaluationMap.evaluateOverlay h E).cutoff c).lift =
        (E.cutoff (cast K.cutoffType c)).lift :=
  hcut R _ h T E c

/-- Admission retains one full admitted source for all raw, background raw
and cutoff samples, with literal tests and matching determinations.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeSourceRestrictedData_fullEvaluationRooms (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K) (V : RoomComplexPathSupply C D) :
    DatumEvaluationRooms K.core (derivativeSourceRestrictedData D K reads hcover hbg hcut) where
  accepts R ι A E :=
    ∃ (sourceA : ControlledPacketTests F b (D.plan (derivBaseRequest D K R)).working ι)
      (sourceE : ∀ i, PacketEvaluation C (sourceA.test i)),
      V.evaluations.accepts (derivBaseRequest D K R) ι sourceA sourceE ∧
      A = sourceA.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R))) rfl ∧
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
theorem derivativeSourceRestrictedData_fullEvaluationRooms_saturate (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K) (V : RoomComplexPathSupply C D)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((derivativeSourceRestrictedData D K reads hcover hbg hcut).plan R).working ι)
    (E : ∀ i, PacketEvaluation K.core (A.test i))
    (h : (derivativeSourceRestrictedData_fullEvaluationRooms D K reads hcover hbg hcut V).accepts R ι A E) :
    ∃ E' : ∀ i, PacketEvaluation K.core (A.test i),
      (derivativeSourceRestrictedData_fullEvaluationRooms D K reads hcover hbg hcut V).accepts R ι A E' ∧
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
    ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R))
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

end Hilbert16.InversePackets.DatumEstimates
