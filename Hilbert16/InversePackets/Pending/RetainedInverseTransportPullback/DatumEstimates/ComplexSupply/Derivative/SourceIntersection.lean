import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ExtendedEvaluationRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SaturatedEvaluation
/-! # Source domains retained in full derivative evaluations

Intersecting the derivative's raw domains with those of its admitted source
keeps every required region and leaves all independent jets unchanged.
Source: 04-calculus.tex:93–109,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Restriction changes neither the retained determination nor any jet. -/
def derivativeEvaluation_restrict {d : ℕ} {g : LiftedFunction Tag d}
    {D U : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input)
    (h : U ⊆ D) : LiftedEvaluation g U input where
  lift := E.lift
  jet := E.jet
  locally_represented z hz := by
    obtain ⟨W, r, hW, hzW, ht, hr⟩ := E.locally_represented z (h hz)
    exact ⟨W, r, hW, hzW, ht, fun w hw => hr w ⟨hw.1, h hw.2⟩⟩

variable {C Q : PacketCore Tag F n b} {W O : PacketRequest m n k b}
  {T : PacketTest F n b O}

/-- Retain both raw source domains in an evaluation of the weakened test.
The two finite threshold lists are combined on the smaller backward
interval. Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,223–241. -/
def derivativeSourceIntersection (h : W.Refines O) (source : PacketEvaluation C T)
    (E : PacketEvaluation Q (T.weaken h)) : PacketEvaluation Q (T.weaken h) where
  domain sign α := E.domain sign α ∩ source.domain sign α
  domain_open sign α := (E.domain_open sign α).inter (source.domain_open sign α)
  raw sign α := derivativeEvaluation_restrict (E.raw sign α) inter_subset_left
  coverageThreshold := ⟨E.coverageThreshold.comparisons ++ source.coverageThreshold.comparisons⟩
  coverage_ready := by
    filter_upwards [E.coverage_ready, source.coverage_ready] with u hu hv
    intro e he
    exact (List.mem_append.mp he).elim (hu e) (hv e)
  requested_band sign j α hα z hz :=
    ⟨E.requested_band sign j α hα
        ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩,
      (source.weaken h).requested_band sign j α hα
        ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_right _ he)⟩⟩
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain l sign α := E.backgroundRawDomain l sign α ∩ source.backgroundRawDomain l sign α
  backgroundRawDomain_open l sign α :=
    (E.backgroundRawDomain_open l sign α).inter (source.backgroundRawDomain_open l sign α)
  backgroundRaw l sign α := derivativeEvaluation_restrict (E.backgroundRaw l sign α) inter_subset_left
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix l sign j z hz :=
    ⟨E.background_zero_prefix l sign j hz, source.background_zero_prefix l sign j (T.weaken_domain_subset h hz)⟩
  background_zero_value := E.background_zero_value
  requested_domains := by
    intro u hu ho
    have he := E.requested_domains u hu ho
    have hs := (source.weaken h).requested_domains u hu ho
    cases hb : u.backgroundNode <;>
      simp only [hb] at he hs ⊢ <;>
      exact fun _ hz =>
        ⟨he ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩,
          hs ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_right _ he)⟩⟩
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

/-- On the common request a point covered by both evaluations is
covered by their intersection. Source: 03-separation.tex:91–147 and
04-calculus.tex:95–109,223–241. -/
theorem derivativeSourceIntersection_coverAt (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation Q (T.weaken h)) {z : ℂ}
    (hs : (T.weaken h).CoverAt source.domain source.backgroundRawDomain z)
    (he : (T.weaken h).CoverAt E.domain E.backgroundRawDomain z) :
    (T.weaken h).CoverAt (derivativeSourceIntersection h source E).domain
      (derivativeSourceIntersection h source E).backgroundRawDomain z :=
  ⟨fun sign α used => ⟨he.1 sign α used, hs.1 sign α used⟩,
    fun v hv l hl ho hz => ⟨he.2 v hv l hl ho hz, hs.2 v hv l hl ho hz⟩⟩

/-- Every derivative raw sample retains the corresponding actual source
raw domain, including terminal labels and labels absent from the tree. -/
theorem derivativeSourceIntersection_source_domain (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation Q (T.weaken h))
    (sign : Bool) (α : PacketLabel m) :
    (derivativeSourceIntersection h source E).domain sign α ⊆ source.domain sign α :=
  inter_subset_right

/-- Background raw samples retain their full source domains as well. -/
theorem derivativeSourceIntersection_source_background_domain (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation Q (T.weaken h))
    (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    (derivativeSourceIntersection h source E).backgroundRawDomain l sign α ⊆
      source.backgroundRawDomain l sign α := inter_subset_right

/-- All ambient jets, including cutoff jets, are literally unchanged. -/
theorem derivativeSourceIntersection_atom_jet (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation Q (T.weaken h))
    (a : PacketAtom Q) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (a.evaluation (derivativeSourceIntersection h source E)).jet word z =
      (a.evaluation E).jet word z := by
  cases a <;> rfl

/-- Every atom retains its actual determination. -/
theorem derivativeSourceIntersection_atom_lift (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation Q (T.weaken h))
    (a : PacketAtom Q) :
    (a.evaluation (derivativeSourceIntersection h source E)).lift =
      (a.evaluation E).lift := by
  cases a <;> rfl

/-- The sampled representative survives saturation followed by source
intersection when the old continuation retained that source sample. -/
theorem derivativeSourceIntersection_raw_sample (h : W.Refines O)
    (source : PacketEvaluation C T) (E : PacketEvaluation Q (T.weaken h))
    (cutoffTags : Q.Cutoff → Tag) {R₀ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} (old : PacketEvaluation Q T₀)
    (sign : Bool) (α : PacketLabel m) {z : ℂ} (hz : z ∈ old.domain sign α)
    (htag : (old.raw sign α).lift = (E.raw sign α).lift)
    (hinput : T.input z = T₀.input z)
    (hbase : z ∈ T.ordinary.domain ∩ T.path.domain)
    (hsource : z ∈ source.domain sign α) :
    z ∈ (derivativeSourceIntersection h source
      (derivativeSaturatedEvaluation E cutoffTags)).domain sign α := by
  refine ⟨?_, hsource⟩
  exact derivativeRepresentativeDomain_transfer (T := T.weaken h)
    (old.raw sign α) hz htag hinput hbase

variable {S : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}

/-- The actual response factory supplies the full evaluations with retained
source domains. Its existing estimates are not projected to these evaluations
until their domain-restriction transport has been proved. -/
def derivativeSourceRestrictedResponseEvaluation (D : PacketData C)
    (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivPlan D K R).working ι)
    (h : A.Covers (derivPlan D K R).comparisons) (hr : derivFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    ∀ i, PacketEvaluation K.core
      (((derivPlannedBaseResponse D K R ι A h hr E).family.test i).weaken
        (PacketRequest.overlay_refines_right
          ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R)))) :=
  let source := derivPlannedBaseResponse D K R ι A h hr E
  fun i => derivativeSourceIntersection
    (PacketRequest.overlay_refines_right
      ((K.evaluationMap.refines _).trans (derivativeForward_refines D K R)))
    (source.evaluation i)
    (K.evaluationMap.evaluateOverlay (derivativeForward_refines D K R) (source.evaluation i))

/-- The concrete response evaluations carry the original source's raw
sample domains, with no additional source-coverage hypothesis. -/
theorem derivativeSourceRestrictedResponseEvaluation_source_domain (D : PacketData C)
    (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivPlan D K R).working ι)
    (h : A.Covers (derivPlan D K R).comparisons) (hr : derivFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) (i : ι)
    (sign : Bool) (α : PacketLabel m) :
    (derivativeSourceRestrictedResponseEvaluation D K R ι A h hr E i).domain sign α ⊆
      ((derivPlannedBaseResponse D K R ι A h hr E).evaluation i).domain sign α :=
  inter_subset_right

end Hilbert16.InversePackets.DatumEstimates
