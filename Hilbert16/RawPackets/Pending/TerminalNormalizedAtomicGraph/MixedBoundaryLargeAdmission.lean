import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargePreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeCone
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The actual shifted middle tuple belongs to its chosen independent source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

/-- A single independent slope cone and the retained half-margins give
actual source admission. No normalized certificate for the old kernel is
assumed. Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem middle_admitted (admitted : ∀ n, sequence n ∈ K.domain) :
    ∀ᶠ n in atTop, F.arguments (sequence (F.index n)) ∈ F.source.room.kernel.domain := by
  obtain ⟨cone⟩ := mixed_undamped_slope_cone_exists F.source
  have hzero : cone.lower = 0 :=
    (cone.lower_limit.resolve_left (not_lt_of_ge cone.lower_nonnegative)).2
  have hu := F.ratio_limit.eventually (gt_mem_nhds cone.upper_limit)
  filter_upwards [F.profiles,F.middle_states,F.parameter_margin,hu] with n hp hs hη hm
  let x := sequence (F.index n)
  change 0 ≤ F.shift x ∧ F.shift x < 1/2 ∧
    ∀ t ∈ Icc (F.shift x) (1-F.shift x), |K.solution x t-F.interior.center| < F.source.room.inRad/2 at hs
  have positive := D.arguments_positive (admitted (F.index n))
  have htime : 0 < 1-2*F.shift x := by linarith only [hs.2.1]
  have hratio := mixedReciprocalMiddle_ratio F.cut (D.arguments x).1 (D.arguments x).2.1 hs.2.1
  have hc : cone.lower < (D.arguments x).2.1/(D.arguments x).1 := by
    rw [hzero]
    exact div_pos positive.2 positive.1
  obtain ⟨hmax,hl,hr,hfl,hfr⟩ := cone.guards _ hc hm
  apply F.source.admitted_arguments
  · exact mul_pos positive.1 htime
  · exact mul_pos positive.2 htime
  · rw [hratio]; exact hmax
  · intro j; change 0 < D.spec.left.rate _ j; rw [hratio]; exact hl j
  · intro j; change 0 < D.spec.right.rate _ j; rw [hratio]; exact hr j
  · intro j hj; rw [hratio]; exact hfl j hj
  · intro j hj; rw [hratio]; exact hfr j hj
  · exact hp.1.trans (half_lt_self F.source.room.amp_pos)
  · exact hp.2.trans (half_lt_self F.source.room.amp_pos)
  · exact (hs.2.2 (F.shift x) ⟨le_rfl,by linarith only [hs.2.1]⟩).trans
      (half_lt_self F.source.room.inRad_pos)
  · exact hη.trans (half_lt_self F.source.room.pSlack_pos)

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
