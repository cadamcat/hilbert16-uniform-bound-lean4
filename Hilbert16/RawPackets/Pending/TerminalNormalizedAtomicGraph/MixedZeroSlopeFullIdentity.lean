import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Full independent transfer and jet identities before graph ties -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

theorem fullFirstValue_original (series : O.EndpointSeries) {x : Space a}
    (hx : x ∈ O.fullEntryDomain) :
    O.fullFirstValue x = K.solution x (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) := by
  have hl := mixedUndampedLeftArguments_original C U hx.1.1
  have ha : mixedUndampedLeftArguments C U.cut x ∈ O.endpointDomain true := hx.2
  rw [hl] at ha
  unfold fullFirstValue
  rw [hl]
  exact (series.2.2 true x hx.1.1 hx.1.2 ha).trans
    (congrArg (K.solution x) (mixedEndpointTime_endpoints _).2.1)

theorem fullMiddleArguments_original (series : O.EndpointSeries) {x : Space a}
    (hx : x ∈ O.fullEntryDomain) :
    O.fullMiddleArguments x = mixedUndampedMiddleArguments (S := S) C U.cut x := by
  unfold fullMiddleArguments mixedUndampedStateMiddleArguments
  rw [O.fullFirstValue_original series hx]
  have hL : (C.layout x).1 ≠ 0 := ((C.admitted x).mp hx.1.1).1.ne'
  simp only [mixedFiniteMiddleParameters,mixedUndampedMiddleArguments,mixedReciprocalMiddleLength,
    mixedReciprocalMiddleDamping]
  rw [mixedProfiles_eq_finite S.left _ _ _ _ hL,mixedProfiles_eq_finite S.right _ _ _ _ hL]

theorem fullMiddleValue_original (series : O.EndpointSeries) (whole : U.WholeMiddle)
    {x : Space a} (hx : x ∈ O.fullSourceDomain) :
    O.fullMiddleValue x = K.solution x (1-mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) := by
  have ha := O.fullMiddleArguments_original series hx.1
  have hn : mixedUndampedMiddleArguments (S := S) C U.cut x ∈ U.source.room.kernel.domain := by
    rw [← ha]
    exact hx.2
  unfold fullMiddleValue
  rw [ha]
  exact (whole x hx.1.1.1 hx.1.1.2.le hn).2.1

theorem fullRightArguments_original (series : O.EndpointSeries) (whole : U.WholeMiddle)
    {x : Space a} (hx : x ∈ O.fullSourceDomain) :
    O.fullRightArguments x = mixedUndampedEndpointArguments C U.cut false x := by
  unfold fullRightArguments mixedUndampedEndpointArguments mixedDampedEndpointArguments
  rw [O.fullMiddleValue_original series whole hx,(mixedEndpointTime_endpoints _).2.2.1]

/-- The two three-stage endpoint identities and the same central source
compose on the open old independent domain, with all intermediate
arguments identified before any graph restriction.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem fullDomain_original (series : O.EndpointSeries) (whole : U.WholeMiddle)
    {x : Space a} (hx : x ∈ O.fullDomain) :
    O.fullMiddleArguments x = mixedUndampedMiddleArguments (S := S) C U.cut x ∧
    O.fullRightArguments x = mixedUndampedEndpointArguments C U.cut false x ∧
    O.fullTransfer x = K.transfer x := by
  have hr := O.fullRightArguments_original series whole hx.1
  have hb : O.fullRightArguments x ∈ O.endpointDomain false := hx.2
  rw [hr] at hb
  refine ⟨O.fullMiddleArguments_original series hx.1.1,hr,?_⟩
  unfold fullTransfer
  rw [hr]
  exact (series.2.2 false x hx.1.1.1.1 hx.1.1.1.2 hb).trans
    ((congrArg (K.solution x) (mixedEndpointTime_endpoints _).2.2.2).trans
      (K.transfer_identity x hx.1.1.1.1).symm)

/-- Actual admissions of the three original source calls and four
ordinary pieces imply the successive independent seven-stage guards.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem fullDomain_admitted (series : O.EndpointSeries) (whole : U.WholeMiddle)
    {x : Space a} (hx : x ∈ mixedUndampedCutDomain C U)
    (hn : mixedUndampedMiddleArguments (S := S) C U.cut x ∈ U.source.room.kernel.domain)
    (hb : ∀ outer, mixedUndampedEndpointArguments C U.cut outer x ∈ O.endpointDomain outer) :
    x ∈ O.fullDomain := by
  have hl : x ∈ O.fullEntryDomain := by
    refine ⟨hx,?_⟩
    change mixedUndampedLeftArguments C U.cut x ∈ O.endpointDomain true
    rw [mixedUndampedLeftArguments_original C U hx.1]
    exact hb true
  have hs : x ∈ O.fullSourceDomain := by
    refine ⟨hl,?_⟩
    change O.fullMiddleArguments x ∈ U.source.room.kernel.domain
    rw [O.fullMiddleArguments_original series hl]
    exact hn
  refine ⟨hs,?_⟩
  change O.fullRightArguments x ∈ O.endpointDomain false
  rw [O.fullRightArguments_original series whole hs]
  exact hb false

/-- Equality on the open full independent domain gives every old
independent derivative, of arbitrary order, before graph ties.
Source: 10-terminal.tex:846–945; 11-counting.tex:742–778. -/
theorem full_old_jets (series : O.EndpointSeries) (whole : U.WholeMiddle)
    (word : List (Fin a)) {x : Space a} (hx : x ∈ O.fullDomain) :
    independentJet word O.fullTransfer x = independentJet word K.transfer x := by
  apply Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq
  filter_upwards [O.fullDomain_open.mem_nhds hx] with y hy
  exact (O.fullDomain_original series whole hy).2.2

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
