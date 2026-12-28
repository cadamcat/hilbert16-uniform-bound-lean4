import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffAdmission
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ExtendedEvaluationRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RawSaturation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
/-! # Every atom sample on a derivative interpolant

Source: 04-calculus.tex:93–109,223–241,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Evaluate the original interpolant through the derivative map, extend
only raw representative domains, and retain its full source domains. -/
def derivativeLiftEvaluation (K : DerivativeConstruction C S slot)
    {R O : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (source : PacketEvaluation C T) :
    PacketEvaluation K.core
      (T.weaken (PacketRequest.overlay_refines_right ((K.evaluationMap.refines R).trans h))) :=
  derivativeSourceRawSaturation
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines R).trans h)) source
    (K.evaluationMap.evaluateOverlay h source)

/-- All atom determinations of the extended derivative evaluation remain
those of their original sources, including terminal and cutoff tags. -/
theorem derivativeLiftEvaluation_atom_lift (K : DerivativeConstruction C S slot)
    (hcut : DerivativeCutoffSources K)
    {R O : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (source : PacketEvaluation C T) (a : PacketAtom K.core) :
    (a.evaluation (derivativeLiftEvaluation K h source)).lift =
      ((derivativeSourceAtom K a).evaluation source).lift := by
  let hO := PacketRequest.overlay_refines_right ((K.evaluationMap.refines R).trans h)
  exact (derivativeSourceIntersection_atom_lift hO source
    (derivativeRawSaturatedEvaluation (K.evaluationMap.evaluateOverlay h source)) a).trans
    ((derivativeRawSaturatedEvaluation_atom_lift (K.evaluationMap.evaluateOverlay h source) a).trans
      (derivativeSourceAtom_lift K hO source (K.evaluationMap.evaluateOverlay h source)
        (K.evaluationMap.evaluateOverlay_lift h source)
        (derivativeForward_terminalLift K h source)
        (fun c => (derivativeForward_cutoff_source K hcut h source c).2) a))

/-- A sample of any original derivative atom survives on the interpolant.
Raw samples use their actual representatives; angular and cutoff samples
use the original source continuation's domain guarantees. -/
theorem derivativeLiftEvaluation_atom_sample (K : DerivativeConstruction C S slot)
    (hcut : DerivativeCutoffSources K)
    {R O : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (source : PacketEvaluation C T)
    {R₀ : PacketRequest m n k b} {T₀ : PacketTest F n b R₀}
    (old : PacketEvaluation K.core T₀) (a : PacketAtom K.core) {z : ℂ}
    (hz : z ∈ a.domain old)
    (htag : (a.evaluation old).lift = ((derivativeSourceAtom K a).evaluation source).lift)
    (hinput : T.input z = T₀.input z)
    (hbase : z ∈ T.ordinary.domain ∩ T.path.domain)
    (hsource : z ∈ (derivativeSourceAtom K a).domain source) :
    z ∈ a.domain (derivativeLiftEvaluation K h source) := by
  let hO := PacketRequest.overlay_refines_right ((K.evaluationMap.refines R).trans h)
  have htags := derivativeLiftEvaluation_atom_lift K hcut h source a
  cases a with
  | raw sign α =>
    exact derivativeSourceRawSaturation_raw_sample hO source
      (K.evaluationMap.evaluateOverlay h source) old sign α hz
      (htag.trans htags.symm) hinput hbase hsource
  | backgroundRaw l sign α =>
    exact derivativeSourceRawSaturation_background_sample hO source
      (K.evaluationMap.evaluateOverlay h source) old l sign α hz
      (htag.trans htags.symm) hinput hbase hsource
  | background sign j _ | logarithm sign j _ =>
    exact T.mem_weaken_domain_of_backstep hO rfl (sign := sign) (j := j) hsource
  | cutoff c =>
    change z ∈ (K.evaluationMap.evaluateOverlay h source).cutoffDomain c
    rw [(derivativeForward_cutoff_source K hcut h source c).1]
    exact hsource

/-- Representatives of one atom with the same retained determination have
the same local ambient germ at the preserved input. -/
theorem derivativeAtom_sameLift_germ {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {Q : PacketCore Tag F n b} (E₀ : PacketEvaluation Q T₀) (E₁ : PacketEvaluation Q T₁)
    (a : PacketAtom Q) {z : ℂ}
    (htag : (a.evaluation E₀).lift = (a.evaluation E₁).lift)
    (hinput : T₁.input z = T₀.input z)
    (r : RepresentativeAt a.function (a.evaluation E₀).lift (T₀.input z))
    (r' : RepresentativeAt a.function (a.evaluation E₁).lift (T₁.input z)) :
    a.function.value r.representative =ᶠ[𝓝 (T₀.input z)] a.function.value r'.representative := by
  have hr' : T₀.input z ∈ a.function.domain r'.representative := hinput ▸ r'.contains
  filter_upwards [(a.function.domain_open r.representative).mem_nhds r.contains,
    (a.function.domain_open r'.representative).mem_nhds hr'] with y hyr hyr'
  exact a.function.overlap r.representative r'.representative
    (r.same_lift.trans (htag.trans r'.same_lift.symm)) ⟨hyr, hyr'⟩

end Hilbert16.InversePackets.DatumEstimates
