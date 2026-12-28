import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedNestedEndpointTime
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Both nested endpoint middles approach the same original interior center -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

theorem MixedBoundaryLargeEndpointData.originalLength_large (T : MixedBoundaryLargeEndpointData F) :
    Tendsto (fun n => (D.arguments (T.originalPoint n)).1) atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) (T.large true)
  rw [MixedBoundaryLargeSource.actualEndpointArguments,F.endpoint_layout]
  apply mul_le_of_le_one_right (D.arguments_positive (T.selection.admitted n)).1.le
  exact (T.middle_admitted n).1.2.le.trans (by norm_num)

/-- A single sufficiently large secondary cut makes BOTH whole
secondary middles arbitrarily close to the same original interior center.
The state radius is chosen before this cut, and the eventual start may
depend on the cut. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778. -/
theorem mixed_boundary_large_secondary_states (T : MixedBoundaryLargeEndpointData F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ᶠ n in atTop, ∀ left : Bool, 2*A < T.endpointClock n left ∧
        ∀ s ∈ Icc (0 : ℝ) 1, |T.secondaryState A n left s| < ε := by
  obtain ⟨B,hB,hstates⟩ := F.interior.interior ε hε
  have hscale : (0 : ℝ) < T.normalization.scale := Nat.cast_pos.mpr T.normalization.scale_positive
  refine ⟨B/(T.normalization.scale : ℝ),div_pos hB hscale,?_⟩
  intro A hBA
  have hA : 0 < A := (div_pos hB hscale).trans_le hBA
  have hbound : B ≤ (T.normalization.scale : ℝ)*A := by
    simpa only [mul_comm] using (div_le_iff₀ hscale).mp hBA
  have hclock : ∀ᶠ n in atTop, ∀ left : Bool, 2*A < T.endpointClock n left :=
    eventually_all.mpr fun left => (T.endpointClock_large left).eventually_gt_atTop (2*A)
  have hlarge := T.originalLength_large.eventually_ge_atTop (2*(T.normalization.scale : ℝ)*A)
  have hs := T.selection.strictMono.tendsto_atTop.eventually hstates
  filter_upwards [hclock,hlarge,hs] with n hq hL hn
  intro left
  refine ⟨hq left,?_⟩
  intro s hs
  let x := T.originalPoint n
  let δ := F.shift x
  have had := D.arguments_positive (T.selection.admitted n)
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds F.cut _ _ F.cut_positive.le had.1 had.2).1,
      (T.middle_admitted n).1.2.le.trans (by norm_num)⟩
  have hfar : (T.normalization.scale : ℝ)*A ≤ (D.arguments x).1*(1-δ) := by
    have hcut : δ < 1/2 := (T.middle_admitted n).1.2
    change 2*(T.normalization.scale : ℝ)*A ≤ (D.arguments x).1 at hL
    nlinarith [mul_le_mul_of_nonneg_left hcut.le had.1.le]
  obtain ⟨ht,hl,hr⟩ := mixed_nested_endpoint_clock_distances (D.arguments x).1 δ
    (T.endpointClock n left) T.normalization.scale A s left had.1.le hδ
    (T.endpointClock_positive n left) (T.endpointClock_identity n left) hA.le (hq left).le hfar hs
  exact hn _ ht (hbound.trans hl) (hbound.trans hr)

end Hilbert16.RawPackets
