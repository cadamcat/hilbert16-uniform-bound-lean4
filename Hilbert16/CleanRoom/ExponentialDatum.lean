import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomial
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorLabelGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.MonomialPacket
import Hilbert16.ExponentialMonomial.SourceControls.PacketData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The source data for a current exponential monomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The monomial's continuation and growth use the same selected input datum.
Source: 04-calculus.tex:223–241,315–354. -/
structure SourceDatum (C : PacketCore T F n b) where
  data : PacketData C
  path : RoomComplexPathSupply C data
  starts : CertifiedFamilyStartRestrictions data.uniform_forward_anchors
  rebases : CertifiedFamilyRebaseDomains data.uniform_forward_anchors
  growth : AvailabilityLabelGrowth data.availability data.uniform_forward_anchors.growthBound

def SourceDatum.ofLaw {C : PacketCore T F n b} (law : ComplexDatumLaw C) : SourceDatum C :=
  ⟨law.choose, law.choose_spec.1.some, law.choose_spec.2.1, law.choose_spec.2.2.1,
    law.choose_spec.2.2.2⟩

variable (C : PacketCore T F n b) (law : ComplexDatumLaw C) (source : SourceDatum C) (γ : Space m)

def coeff (sign : Bool) (j : Fin m) (l : LaterRate j) := scaleGerm C sign l.val

def rep (sign : Bool) (j : Fin m) (l : LaterRate j) : OrdinaryCoefficient n b (coeff C sign j l) :=
  scaleRepresentative C sign l.val

/-- Each source request pays the Taylor factors of all requested
labels, including the labels of a later subrequest.
Source: `04-calculus.tex:95–109,288–306,315–354`. -/
theorem factor_refines {R Q L : PacketRequest m n k b}
    (paid : (displayedSourceRequest F C γ (coeff C) (rep C) R).Refines Q)
    (le : L.Refines (displayedMergeRequest F C γ (coeff C) (rep C) R Q)) :
    (displayedFactorDemand C γ L).Refines Q := by
  have sub := le.trans (displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R Q paid)
  obtain ⟨hl,hj,hd,hu,hw,he,ht,hn,hN,hT,hb,hs,hg,hr⟩ := sub
  refine ⟨hl,hj,hd,?_,hw,he,ht,hn,hN,hT,hb,hs,hg,hr⟩
  intro u mem
  rcases List.mem_append.mp mem with use | factor
  · exact hu u use
  apply paid.2.2.2.1
  rcases List.mem_append.mp factor with label | occurrence
  · obtain ⟨p, hp, hf⟩ := List.mem_flatMap.mp label
    exact taylorFactorUses_subset_of_label F C γ (coeff C) (rep C) R
      (le.1 (Finset.mem_toList.mp hp)) u hf
  · obtain ⟨v, hv, hf⟩ := List.mem_flatMap.mp occurrence
    have main : v.backgroundNode = none := by
      by_contra background
      simp [taylorFactorUsesAt, background] at hf
    exact taylorFactorUses_subset_of_use F C γ (coeff C) (rep C) R
      (le.2.2.2.1 v hv) main u hf

/-- Keep the determining jet order of the original chart so that
the very same interpolation can supply all factors. The complete
band tag of the displayed core already determines its primitive.
Source: `04-calculus.tex:223–241,315–354,663–673`. -/
def datumOn (D : PacketData C) : PacketData (currentCore C γ) :=
  { displayedSourcePacketData C D γ (coeff C) (rep C) with
    coherenceOrder := D.coherenceOrder
    coherence := PacketCoherence.ofPrimitiveLiftInjective _ _ _ (fun _ _ h => h) }

def datum : PacketData (currentCore C γ) := datumOn C γ law.choose

def demandOn (D : PacketData C) := displayedBaseRequest F C γ (coeff C) (rep C) D

def demand := demandOn C γ law.choose

theorem paid (R : PacketRequest m n k b) :
    (displayedSourceRequest F C γ (coeff C) (rep C) R).Refines
      (source.data.plan (demandOn C γ source.data R)).working :=
  (displayedSourceRequest_growthExtension_base F C γ (coeff C) (rep C) source.data R).refines.trans
    (source.data.plan _).refines

/-- The factor inventory is computed at the same finite demand
as the actual chosen source and the continuation of its histories.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–354`. -/
theorem datum_growth :
    AvailabilityLabelGrowth (datumOn C γ source.data).availability
      (datumOn C γ source.data).uniform_forward_anchors.growthBound := by
  intro h L le
  exact displayedLabelGrowth_ofFactorDemand F C γ (coeff C) (rep C) h.source_refines Unit
    (source.data.availability.state h.baseHistory).family
    (source.data.availability.state h.baseHistory).evaluation _ L le.1
    (source.growth h.baseHistory _ (factor_refines C γ h.source_refines le))

#print axioms factor_refines
#print axioms datum
#print axioms datum_growth

end Hilbert16.CleanRoom.Calculation.Exponential
