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
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffAdmission
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceRestrictedData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Simultaneous source samples for every derivative atom

Source: 04-calculus.tex:93–109,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Send each derivative atom to its same-label source, transporting cutoff indices. -/
def derivativeSourceAtom (K : DerivativeConstruction C S slot) : PacketAtom K.core → PacketAtom C
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff (cast K.cutoffType c)

/-- Band and terminal determinations, together with the cutoff determinations,
give matching source tags for every atom, including labels outside the tree. -/
theorem derivativeSourceAtom_lift (K : DerivativeConstruction C S slot)
    {W O : PacketRequest m n k b} {T : PacketTest F n b O} (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation K.core (T.weaken h))
    (hlift : E.lift = source.lift) (hterminal : E.terminalLift = source.terminalLift)
    (hcutoff : ∀ c, (E.cutoff c).lift = (source.cutoff (cast K.cutoffType c)).lift)
    (a : PacketAtom K.core) :
    (a.evaluation E).lift = ((derivativeSourceAtom K a).evaluation source).lift := by
  cases a with
  | raw sign α =>
    rcases α with ⟨j, ν⟩
    induction j using Fin.lastCases with
    | last =>
      exact (E.raw_terminal_lift sign ν).trans
        ((congrFun hterminal sign).trans (source.raw_terminal_lift sign ν).symm)
    | cast j =>
      exact (E.raw_lift sign j ν).trans
        ((congrFun (congrFun hlift sign) j).trans (source.raw_lift sign j ν).symm)
  | backgroundRaw l sign α =>
    rcases α with ⟨j, ν⟩
    induction j using Fin.lastCases with
    | last =>
      exact (E.backgroundRaw_terminal_lift l sign ν).trans
        ((congrFun hterminal sign).trans (source.backgroundRaw_terminal_lift l sign ν).symm)
    | cast j =>
      exact (E.backgroundRaw_lift l sign j ν).trans
        ((congrFun (congrFun hlift sign) j).trans (source.backgroundRaw_lift l sign j ν).symm)
  | background sign j l =>
    exact (E.background_lift sign j l).trans
      ((congrFun (congrFun hlift sign) j).trans (source.background_lift sign j l).symm)
  | logarithm sign j l =>
    exact (E.logarithm_lift sign j l).trans
      ((congrFun (congrFun hlift sign) j).trans (source.logarithm_lift sign j l).symm)
  | cutoff c => exact hcutoff c

/-- Weakening restricts the angular atom domains to the new cut. The remaining
source-domain inclusions cover raw, background raw and cutoff atoms. -/
theorem derivativeSourceAtom_domain (K : DerivativeConstruction C S slot)
    {W O : PacketRequest m n k b} {T : PacketTest F n b O} (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation K.core (T.weaken h))
    (hraw : ∀ sign α, E.domain sign α ⊆ source.domain sign α)
    (hback : ∀ l sign α, E.backgroundRawDomain l sign α ⊆ source.backgroundRawDomain l sign α)
    (hcutoff : ∀ c, E.cutoffDomain c ⊆ source.cutoffDomain (cast K.cutoffType c))
    (a : PacketAtom K.core) :
    a.domain E ⊆ (derivativeSourceAtom K a).domain source := by
  cases a with
  | raw sign α => exact hraw sign α
  | backgroundRaw l sign α => exact hback l sign α
  | background sign j _ | logarithm sign j _ =>
    exact fun _ hz => T.weaken_domain_subset h (sign := sign) (j := j) hz
  | cutoff c => exact hcutoff c

/-- One admitted source simultaneously contains all atom samples and retains
all their determinations. The source is chosen before any atom or point.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeFullAdmission_source_atoms (D : PacketData C)
    (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) (hbg : DerivativeBackgroundDomains K)
    (hcut : DerivativeCutoffSources K) (V : RoomComplexPathSupply C D)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((derivativeSourceRestrictedData D K reads hcover hbg hcut).plan R).working ι)
    (E : ∀ i, PacketEvaluation K.core (A.test i))
    (h : (derivativeSourceRestrictedData_fullEvaluationRooms D K reads hcover hbg hcut V).accepts R ι A E) :
    ∃ (sourceA : ControlledPacketTests F b (D.plan (derivBaseRequest D K R)).working ι)
      (sourceE : ∀ i, PacketEvaluation C (sourceA.test i)),
      V.evaluations.accepts (derivBaseRequest D K R) ι sourceA sourceE ∧
      A = sourceA.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R))) rfl ∧
      ∀ i (a : PacketAtom K.core),
        a.domain (E i) ⊆ (derivativeSourceAtom K a).domain (sourceE i) ∧
        (a.evaluation (E i)).lift = ((derivativeSourceAtom K a).evaluation (sourceE i)).lift := by
  obtain ⟨sourceA, sourceE, hs, hf, hlift, hterminal, hraw, hback, hcutoff⟩ := h
  subst A
  refine ⟨sourceA, sourceE, hs, rfl, ?_⟩
  intro i a
  let hO := PacketRequest.overlay_refines_right
    ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R))
  exact ⟨derivativeSourceAtom_domain K hO (sourceE i) (E i) (hraw i) (hback i)
      (fun c => (hcutoff i c).1) a,
    derivativeSourceAtom_lift K hO (sourceE i) (E i) (hlift i) (hterminal i)
      (fun c => (hcutoff i c).2) a⟩

end Hilbert16.InversePackets.DatumEstimates
