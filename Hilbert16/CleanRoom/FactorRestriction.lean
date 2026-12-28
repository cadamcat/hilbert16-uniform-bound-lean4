import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.FactorDomain
import Hilbert16.CleanRoom.FactorRequest
import Hilbert16.CleanRoom.FactorUse
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictedDifferentiatedBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictionFormulas
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.EvaluationWindow
/-! # Restriction of differentiated samples to the actual operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {R W O : PacketRequest m n k b}
  {t : PacketTest F n b O}
  (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  (h : W.Refines O) (source : PacketEvaluation C t)
  (E : PacketEvaluation (derivativeConstruction C law i).core (t.weaken h))
  (paid : (factorRequest C law i R).Refines O)
  (labels : W.labels ⊆ R.labels) (uses : ∀ u ∈ W.domainUses, u ∈ R.domainUses)

/-- Intersect only the main raw domains. The working test and
every chosen jet stay unchanged. Both the original and the
continued evaluation can be narrowed this way.
Source: `04-calculus.tex:95–109,128–133,223–241,356–402`. -/
def restrictFactors (_paid : (factorRequest C law i R).Refines O)
    (_labels : W.labels ⊆ R.labels) (_uses : ∀ u ∈ W.domainUses, u ∈ R.domainUses) :
    PacketEvaluation (derivativeConstruction C law i).core (t.weaken h) :=
  { E with
    domain := fun s α => E.domain s α ∩ factorDomain law i source s α
    domain_open := fun s α => (E.domain_open s α).inter (factorDomain_open law i source s α)
    raw := fun s α => derivativeEvaluation_restrict (E.raw s α) inter_subset_left
    coverageThreshold := intersectionThreshold E.coverageThreshold source.coverageThreshold
    coverage_ready := by
      filter_upwards [E.coverage_ready, source.coverage_ready] with v he hs
      intro e mem
      exact (List.mem_append.mp mem).elim (he e) (hs e)
    requested_band := fun s j α hα _ hz =>
      ⟨E.requested_band s j α hα (intersectionRegion_left hz),
        factorDomain_label law i source _paid s j α (_labels hα)
          (source.coverAtOfWindow (intersectionSourceWindow h hz.2))
          (t.ownerRegion_weaken_subset h s j .band hz.1)⟩
    raw_lift := E.raw_lift
    raw_terminal_lift := E.raw_terminal_lift
    requested_domains := by
      intro u hu guard
      have old := E.requested_domains u hu guard
      cases node : u.backgroundNode with
      | none =>
        simp only [node] at old ⊢
        exact fun _ hz => ⟨old (intersectionRegion_left hz),
          factorDomain_use law i source _paid u (_uses u hu) guard
            (source.coverAtOfWindow (intersectionSourceWindow h hz.2))
            (t.ownerRegion_weaken_subset h u.sign u.owner u.region hz.1)⟩
      | some l =>
        simp only [node] at old ⊢
        exact intersectionRegion_left.trans old }

/-- The same pointwise argument applies on both the family's interval
and the seed interval. Source: 03-separation.tex:91–147 and
04-calculus.tex:46–77,95–109,245–268,356–402. -/
theorem restrictFactors_coverAt {z : ℂ}
    (hs : t.CoverAt source.domain source.backgroundRawDomain z)
    (he : (t.weaken h).CoverAt E.domain E.backgroundRawDomain z) :
    let V := restrictFactors law i h source E paid labels uses
    (t.weaken h).CoverAt V.domain V.backgroundRawDomain z := by
  refine ⟨fun s α used => ⟨he.1 s α used, ?_⟩, he.2⟩
  rcases used with ⟨j, a, rfl, hα, hz⟩ | ⟨u, hu, _, rfl, rfl, own, hz⟩
  · exact factorDomain_label law i source paid s j a (labels hα) hs
      (t.ownerRegion_weaken_subset h s j .band hz)
  · exact factorDomain_use law i source paid u (uses _ hu) own hs
      (t.ownerRegion_weaken_subset h u.sign u.owner u.region hz)

theorem restrictFactors_lift (a : PacketAtom (derivativeConstruction C law i).core) :
    (a.evaluation (restrictFactors law i h source E paid labels uses)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

theorem restrictFactors_jet (a : PacketAtom (derivativeConstruction C law i).core)
    (w : List (ComplexDerivativeSlot (n+k))) (z : ℂ) :
    (a.evaluation (restrictFactors law i h source E paid labels uses)).jet w z =
      (a.evaluation E).jet w z := by
  cases a <;> rfl

#print axioms restrictFactors
#print axioms restrictFactors_jet

end Hilbert16.CleanRoom.Calculation
