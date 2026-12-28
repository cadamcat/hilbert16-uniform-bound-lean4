import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfileLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Independent rooms on one actual normalized endpoint selection -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

theorem MixedBoundaryLargeEndpointData.secondaryArguments_layout (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (left : Bool) :
    ((T.source left).room.certificate (T.source left).positive).layout (T.secondaryArguments A n left) =
      (T.endpointClock n left-2*A,
        layerProfiles T.normalization.left A 1
          (mixedPositiveAmplitudes D.spec.left (D.referenceCertificate.layout (T.endpointPoint n left)).2.2.1),
        layerProfiles T.normalization.right A 1
          (mixedPositiveAmplitudes D.spec.right (D.referenceCertificate.layout (T.endpointPoint n left)).2.2.2.1),
        T.secondaryState A n left 0,
        mixedIntegerParameter (A/T.endpointClock n left) (mixedBoundedWParameters D.referenceCertificate (T.endpointPoint n left))) :=
  (layerEquiv _ _ _).apply_symm_apply _

/-- The original endpoint source data construct both admitted call
rooms after one common compact selection of their actual input states.
All profile and parameter copies remain independent, and the original
middle room survives on the same subsequence.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_boundary_large_secondary_call_rooms (T : MixedBoundaryLargeEndpointData F) :
    Nonempty (MixedBoundaryLargeSecondaryCallData T) := by
  obtain ⟨B⟩ := mixed_boundary_large_secondary_cut_exists T
  obtain ⟨N,hN⟩ := eventually_atTop.mp (B.states.and B.admitted)
  let point := fun n left => T.secondaryState B.cut (n+N) left 0
  let box : Set (Bool → ℝ) := Set.pi univ
    (fun left => Icc (-((T.source left).room.inRad/2)) ((T.source left).room.inRad/2))
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have inside (n : ℕ) : point n ∈ box := by
    intro left _
    exact abs_le.mp (((hN (n+N) (by omega)).1 left).2 0 (by norm_num)).le
  obtain ⟨v,hv,σ,hσ,hconv⟩ := hc.tendsto_subseq inside
  let τ := fun n => σ n+N
  have hτ : StrictMono τ := fun _ _ hij => Nat.add_lt_add_right (hσ hij) N
  have hi (left : Bool) : Tendsto (fun n => T.secondaryState B.cut (τ n) left 0) atTop (𝓝 (v left)) :=
    tendsto_pi_nhds.mp hconv left
  have hvhalf (left : Bool) : |v left| ≤ (T.source left).room.inRad/2 :=
    abs_le.mpr (hv left (mem_univ _))
  have hinput (left : Bool) : |v left| < (T.source left).room.inRad :=
    (hvhalf left).trans_lt (half_lt_self (T.source left).room.inRad_pos)
  have make (left : Bool) : Nonempty (LargeTerminalCallRoom (T.source left).call
      (fun n => T.secondaryArguments B.cut (τ n) left)) := by
    obtain ⟨he,hh⟩ := mixed_integer_profiles_limits D.referenceCertificate T.normalization
      (fun n => T.endpointPoint n left) (T.endpointLimit left) (T.ordinary left) B.cut
    have heBound : ‖layerProfiles T.normalization.left B.cut 1
        (mixedPositiveAmplitudes D.spec.left (D.referenceCertificate.layout (T.endpointLimit left)).2.2.1)‖ < (T.source left).room.amp :=
      (le_of_tendsto he.norm (Eventually.of_forall fun n => (B.profiles n left).1.le)).trans_lt
        (half_lt_self (T.source left).room.amp_pos)
    have hhBound : ‖layerProfiles T.normalization.right B.cut 1
        (mixedPositiveAmplitudes D.spec.right (D.referenceCertificate.layout (T.endpointLimit left)).2.2.2.1)‖ < (T.source left).room.amp :=
      (le_of_tendsto hh.norm (Eventually.of_forall fun n => (B.profiles n left).2.le)).trans_lt
        (half_lt_self (T.source left).room.amp_pos)
    refine mixed_integer_independent_room (T.source left)
      (fun n => T.secondaryArguments B.cut (τ n) left) _ _ (v left)
      ?_ ?_ ?_ ?_ ?_ heBound hhBound ?_
    · simpa only [T.secondaryArguments_layout] using! (B.residual_large left).comp hτ.tendsto_atTop
    · simpa only [T.secondaryArguments_layout] using! he.comp hτ.tendsto_atTop
    · simpa only [T.secondaryArguments_layout] using! hh.comp hτ.tendsto_atTop
    · simpa only [T.secondaryArguments_layout] using! hi left
    · simpa only [T.secondaryArguments_layout] using! (B.parameters left).comp hτ.tendsto_atTop
    · change |v left-0| < (T.source left).room.inRad
      simpa only [sub_zero] using hinput left
  let rooms := fun left : Bool => Classical.choice (make left)
  refine ⟨{ cutData := B,subsequence := τ,strictMono := hτ,inputLimit := v
            input_margin := hinput,input_converges := hi
            middleRoom := terminalCallRoom_subsequence F.middleCall
              (fun n => F.middleAnchor (T.originalPoint n))
              τ hτ.tendsto_atTop T.middleRoom
            room_family := ⟨rooms⟩,tail := ?_ }⟩
  intro n left
  have hn := hN (σ n+N) (by omega)
  exact ⟨(hn.1 left).1,(hn.1 left).2,hn.2 left⟩

end Hilbert16.RawPackets
