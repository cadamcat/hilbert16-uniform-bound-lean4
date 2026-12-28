import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBroadBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointNonclockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointOriginalFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedIntegerSource
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Zero-slope endpoint sources with concrete plans

Both endpoint fields use the integer source factory. The chosen source
keeps the concrete plan of that library.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–789,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}

theorem mixed_zero_slope_endpoint_sources_forward
    (U : MixedUndampedPreparedSource C V limit 0 rates)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (middle : U.MiddleCallRoom) :
    ∃ D : MixedZeroSlopeEndpointData U,
      ∀ left, PrimitiveLibraryForwardPlanSources (D.source left).library := by
  obtain ⟨Q, tail, ⟨room⟩⟩ := middle
  obtain ⟨σ, hσ, β, ξ, hβ, hβS, hbox, hconv, hpaths⟩ :=
    mixed_endpoint_nonclock_selection U working Q (fun n => (tail n).1)
  let Q' := Q.reindex σ hσ
  let room' := terminalCallRoom_subsequence U.middleCall
    (fun n => mixedUndampedMiddleAnchor C U.cut Q.swapped (sequence (V.subsequence (Q.subsequence n))))
    σ hσ.tendsto_atTop room
  have hrates := mixed_zero_ratio_actual_rates C (sequence ∘ V.subsequence)
    (fun n => admitted (V.subsequence n)) U.ratio_limit
  obtain ⟨hl, hw⟩ := mixed_zero_slope_endpoint_clocks U admitted
  have clocks (left : Bool) (n : ℕ) := mixedDampedEndpointArguments_clocks C U.cut left
    (sequence (V.subsequence (Q'.subsequence n)))
    (((C.admitted _).mp (Q'.admitted n)).1.ne') (((C.admitted _).mp (Q'.admitted n)).2.1.ne')
  have large (left : Bool) : Tendsto (fun n => (C.layout (mixedUndampedEndpointArguments C U.cut left
      (sequence (V.subsequence (Q'.subsequence n))))).1) atTop atTop :=
    (hl.comp Q'.strictMono.tendsto_atTop).congr' (Eventually.of_forall fun n => (clocks left n).1.symm)
  have finite (left : Bool) : Tendsto (fun n => (C.layout (mixedUndampedEndpointArguments C U.cut left
      (sequence (V.subsequence (Q'.subsequence n))))).2.1) atTop (𝓝 U.cut) :=
    (hw.comp Q'.strictMono.tendsto_atTop).congr' (Eventually.of_forall fun n => (clocks left n).2.symm)
  have hdata (left : Bool) := mixed_broad_bounded_W_field_room C hrates
    (fun n => mixedUndampedEndpointArguments C U.cut left (sequence (V.subsequence (Q'.subsequence n))))
    (ξ left) (hconv left) U.cut U.cut_positive.le (finite left) β hβS (hbox left)
  let R := fun left : Bool => Classical.choice (mixed_bounded_W_field_room_from_box C hrates (ξ left) U.cut
    U.cut_positive.le β (hbox left) V.center V.center_room)
  obtain ⟨N⟩ := mixed_charge_normalization_exists S
  let sources := fun left : Bool =>
    Classical.choose (mixed_integer_source_with_forwardPlan (R left) N)
  have hsrc : ∀ left, PrimitiveLibraryForwardPlanSources (sources left).library :=
    fun left => Classical.choose_spec (mixed_integer_source_with_forwardPlan (R left) N)
  refine ⟨{ selection := Q', middleRoom := room', middle_admitted := fun n => tail (σ n)
            bound := β, bound_positive := hβ, bound_small := hβS
            endpointLimit := ξ, limit_box := hbox, ordinary := hconv, large := large, finite := finite
            parameters := fun left => (hdata left).1, initial := fun left => (hdata left).2.1
            fieldRoom := R, normalization := N, source := sources, paths := ?_ }, hsrc⟩
  intro n left t ht
  let x := sequence (V.subsequence (Q'.subsequence n))
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  have had := (C.admitted x).mp (Q'.admitted n)
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds U.cut _ _ U.cut_positive.le had.1 had.2.1).1,
      (show δ < 1/2 from (tail (σ n)).1).le.trans (by norm_num)⟩
  exact ⟨hpaths n left t ht,
    mixed_endpoint_original_derivative C δ left x (Q'.admitted n) hδ _ t ht,
    mixed_endpoint_original_domain C δ left x (Q'.admitted n) hδ _ t ht⟩

theorem mixed_zero_slope_endpoint_sources_concrete
    (U : MixedUndampedPreparedSource C V limit 0 rates)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (middle : U.MiddleCallRoom) :
    ∃ D : MixedZeroSlopeEndpointData U,
      ∀ left, PrimitiveLibraryConcretePlanSources (D.source left).library := by
  obtain ⟨D, forward⟩ := mixed_zero_slope_endpoint_sources_forward U admitted working middle
  exact ⟨D, fun left => (forward left).concretePlans⟩

end Hilbert16.RawPackets
