import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneFullAdmission
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneReadiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneSourceData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.RequestUnion
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Request-local readiness for complex derivative interpolation

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The input pays the derivative output's numerical controls and contains
an actual ready source preparation. The source is paid before applying the
internal derivative preparation, which can add further finite demands.
Source: 03-separation.tex:91–112; 04-calculus.tex:223–241,356–402. -/
def derivativeMonotoneLiftReady (D : PacketData C)
    (K : DerivativeConstruction C S slot) (V : RoomComplexPathSupply C D)
    (R Q : PacketRequest m n k b) : Prop :=
  derivativeMonotoneReady D K 0 0 R Q ∧
    V.ready (derivativeMonotoneBaseRequest D K R) Q

/-- Select the actual source demand and the derivative output's finite
controls, then unite them before choosing any controlled family. The ordinary
requirements and orders may increase with this request.
Source: 03-separation.tex:91–112; 04-calculus.tex:223–241,356–402. -/
theorem derivativeMonotoneReady_with_source_exists (D : PacketData C)
    (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b)
    {sourceReady : PacketRequest m n k b → Prop}
    (prepare : ∃ Q, sourceReady Q)
    (joins : ∀ Q, sourceReady Q → Q.retainedJoins = (derivativeMonotoneBaseRequest D K R).retainedJoins)
    (enlarge : ∀ Q Q', sourceReady Q → Q.Refines Q' → Q'.retainedJoins = Q.retainedJoins →
      (∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers) →
      Q'.safeIntervalLength ≤ Q.safeIntervalLength → Q.collarWindowConstant ≤ Q'.collarWindowConstant →
      sourceReady Q') :
    ∃ Q, derivativeMonotoneReady D K 0 0 R Q ∧ sourceReady Q := by
  obtain ⟨source, hsource⟩ := prepare
  obtain ⟨target, htarget, _⟩ := derivativeMonotoneReady_exists D K 0 0 R
  have hsourceJoins : source.retainedJoins = R.retainedJoins :=
    (joins source hsource).trans
      (derivativeMonotonePrepared_controlsLoose K R).retainedJoins
  have htargetJoins : target.retainedJoins = R.retainedJoins := htarget.2.1
  let Q := finiteRequestUnion source target
  have hQsource : Q.retainedJoins = source.retainedJoins := by
    change source.retainedJoins ∪ target.retainedJoins = source.retainedJoins
    rw [hsourceJoins, htargetJoins, Finset.union_self]
  have hQtarget : Q.retainedJoins = target.retainedJoins :=
    hQsource.trans (hsourceJoins.trans htargetJoins.symm)
  refine ⟨Q, ?_, ?_⟩
  · exact derivativeMonotoneReady_enlarge D K htarget
      (finiteRequestUnion_refines_right source target) hQtarget
      (finiteRequestUnion_buffers source target).2 (min_le_right _ _) (le_max_right _ _)
  · exact enlarge source Q hsource
      (finiteRequestUnion_refines_left source target) hQsource
      (finiteRequestUnion_buffers source target).1 (min_le_left _ _) (le_max_left _ _)

/-- Pay the source continuation's readiness and the derivative's finite
controls at a single common request. -/
theorem derivativeMonotoneLiftReady_exists (D : PacketData C)
    (K : DerivativeConstruction C S slot) (V : RoomComplexPathSupply C D)
    (R : PacketRequest m n k b) :
    ∃ Q, derivativeMonotoneLiftReady D K V R Q :=
  derivativeMonotoneReady_with_source_exists D K R (V.ready_exists _)
    (fun Q ready => V.ready_input_joins _ Q ready) (V.ready_enlarge _)

/-- Enlarging the public input retains its chosen source preparation before
the derivative's internal request is formed.
Source: 03-separation.tex:106–112; 04-calculus.tex:227–231. -/
theorem derivativeMonotoneLiftReady_enlarge (D : PacketData C)
    (K : DerivativeConstruction C S slot) (V : RoomComplexPathSupply C D)
    {R Q Q' : PacketRequest m n k b} (h : derivativeMonotoneLiftReady D K V R Q)
    (hr : Q.Refines Q') (hj : Q'.retainedJoins = Q.retainedJoins)
    (hb : ∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers)
    (hs : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (hc : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    derivativeMonotoneLiftReady D K V R Q' :=
  ⟨derivativeMonotoneReady_enlarge D K h.1 hr hj hb hs hc,
    V.ready_enlarge _ Q Q' h.2 hr hj hb hs hc⟩

/-- The internally prepared paying input refines the selected ready source,
keeping its angular controls. Its additional side weight needs no
monotonicity assumption on the datum's growth bound.
Source: 03-separation.tex:91–112; 04-calculus.tex:223–241,356–402. -/
theorem derivativeMonotoneBaseReady_of_source (D : PacketData C)
    (K : DerivativeConstruction C S slot) {Q : PacketRequest m n k b}
    {sourceReady : PacketRequest m n k b → Prop} (ready : sourceReady Q)
    (enlarge : ∀ Q Q', sourceReady Q → Q.Refines Q' → Q'.retainedJoins = Q.retainedJoins →
      (∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers) →
      Q'.safeIntervalLength ≤ Q.safeIntervalLength → Q.collarWindowConstant ≤ Q'.collarWindowConstant →
      sourceReady Q') :
    sourceReady (derivativeMonotoneBaseRequest D K Q) := by
  have hQB : Q.Refines (derivativeMonotoneBaseRequest D K Q) :=
    (derivativeMonotoneControlPlan K Q).refines.trans
      ((K.evaluationMap.refines _).trans
        (PacketRequest.growthExtension_raiseSideWeight _ _).refines)
  have hcontrols := derivativeMonotonePrepared_controlsLoose K Q
  exact enlarge Q (derivativeMonotoneBaseRequest D K Q) ready hQB
    hcontrols.retainedJoins (fun p hp => hcontrols.angularBufferPowers.symm ▸ hp)
    hcontrols.safeIntervalLength.le hcontrols.collarWindowConstant.symm.le

/-- A derivative-ready input gives a ready request at the actual source plan. -/
theorem derivativeMonotoneLiftReady_base (D : PacketData C)
    (K : DerivativeConstruction C S slot) (V : RoomComplexPathSupply C D)
    {R Q : PacketRequest m n k b} (h : derivativeMonotoneLiftReady D K V R Q) :
    V.ready (derivativeMonotoneBaseRequest D K R) (derivativeMonotoneBaseRequest D K Q) :=
  derivativeMonotoneBaseReady_of_source D K h.2 (V.ready_enlarge _)

/-- All output controls and the fixed identifying order belong to the
installed data. Source: 04-calculus.tex:223–241,356–402.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeMonotoneLiftReady_output (D : PacketData C)
    (K : DerivativeConstruction C S slot) (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K)
    (V : RoomComplexPathSupply C D) {R Q : PacketRequest m n k b}
    (h : derivativeMonotoneLiftReady D K V R Q) :
    let D' := derivativeMonotoneSourceRestrictedData D K reads hcover hbg hcut
    R.Refines (D'.plan Q).working ∧
      (D'.plan Q).working.retainedJoins = R.retainedJoins ∧
      (∀ p ∈ R.angularBufferPowers, p ∈ (D'.plan Q).working.angularBufferPowers) ∧
      (D'.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength ∧
      R.collarWindowConstant ≤ (D'.plan Q).working.collarWindowConstant ∧
      D'.coherenceOrder ≤ (D'.plan Q).working.jetOrder ∧ PlannedOutputControls D' R Q := by
  have hbase := derivativeMonotoneLiftReady_base D K V h
  have hp := derivativeMonotoneReady_plan D K V h.1 hbase
  refine ⟨hp.1, hp.2.1, ?_, ?_, ?_, hp.2.2, h.1.2.2.2.2.2.1⟩
  · exact fun p hmem => (derivativeMonotonePlan D K Q).buffer_requests p (h.1.2.2.1 p hmem)
  · exact (derivativeMonotonePlan D K Q).safe_interval.trans h.1.2.2.2.1
  · exact h.1.2.2.2.2.1.trans (derivativeMonotonePlan D K Q).collar_window

end Hilbert16.InversePackets.DatumEstimates
