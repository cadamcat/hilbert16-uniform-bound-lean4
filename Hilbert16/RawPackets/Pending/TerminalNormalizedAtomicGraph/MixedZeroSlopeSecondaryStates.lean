import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedNestedEndpointTime
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Both secondary middles enter the same previously chosen state center -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

theorem MixedZeroSlopeEndpointData.originalLength_large (D : MixedZeroSlopeEndpointData U) :
    Tendsto (fun n => (C.layout (D.originalPoint n)).1) atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) (D.large true)
  rw [mixedUndampedEndpointArguments,mixedDampedEndpointArguments,mixedEndpointArguments_layout]
  apply mul_le_of_le_one_right ((C.admitted _).mp (D.selection.admitted n)).1.le
  exact (D.middle_admitted n).1.le.trans (by norm_num)

/-- A single sufficiently large secondary cut makes BOTH whole
secondary middles arbitrarily close to the same original interior center.
The state radius is chosen before this cut, and the eventual start may
depend on the cut. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778. -/
theorem mixed_zero_slope_secondary_states (D : MixedZeroSlopeEndpointData U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ᶠ n in atTop, ∀ left : Bool, 2*A < D.endpointClock n left ∧
        ∀ s ∈ Icc (0 : ℝ) 1, |D.secondaryState A n left s| < ε := by
  obtain ⟨B,hB,hstates⟩ := V.interior ε hε
  have hscale : (0 : ℝ) < D.normalization.scale := Nat.cast_pos.mpr D.normalization.scale_positive
  refine ⟨B/(D.normalization.scale : ℝ),div_pos hB hscale,?_⟩
  intro A hBA
  have hA : 0 < A := (div_pos hB hscale).trans_le hBA
  have hbound : B ≤ (D.normalization.scale : ℝ)*A := by
    simpa only [mul_comm] using (div_le_iff₀ hscale).mp hBA
  have hclock : ∀ᶠ n in atTop, ∀ left : Bool, 2*A < D.endpointClock n left :=
    eventually_all.mpr fun left => (D.endpointClock_large left).eventually_gt_atTop (2*A)
  have hlarge := D.originalLength_large.eventually_ge_atTop (2*(D.normalization.scale : ℝ)*A)
  have hs := D.selection.strictMono.tendsto_atTop.eventually hstates
  filter_upwards [hclock,hlarge,hs] with n hq hL hn
  intro left
  refine ⟨hq left,?_⟩
  intro s hs
  let x := D.originalPoint n
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  have had := (C.admitted x).mp (D.selection.admitted n)
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds U.cut _ _ U.cut_positive.le had.1 had.2.1).1,
      (D.middle_admitted n).1.le.trans (by norm_num)⟩
  have hfar : (D.normalization.scale : ℝ)*A ≤ (C.layout x).1*(1-δ) := by
    have hcut : δ < 1/2 := (D.middle_admitted n).1
    change 2*(D.normalization.scale : ℝ)*A ≤ (C.layout x).1 at hL
    nlinarith [mul_le_mul_of_nonneg_left hcut.le had.1.le]
  obtain ⟨ht,hl,hr⟩ := mixed_nested_endpoint_clock_distances (C.layout x).1 δ
    (D.endpointClock n left) D.normalization.scale A s left had.1.le hδ
    (D.endpointClock_positive n left) (D.endpointClock_identity n left) hA.le (hq left).le hfar hs
  exact hn _ ht (hbound.trans hl) (hbound.trans hr)

end Hilbert16.RawPackets
