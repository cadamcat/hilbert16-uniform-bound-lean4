import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedCutError
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedOriginalDecay
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # Small actual states at both reciprocal-clock cuts -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- After any prescribed fixed cut, choose a larger one making both
actual cut states small on one tail of the original sequence. The target
radius is fixed before choosing the cut, and the original working room
supplies the whole-trajectory bound.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_damped_reciprocal_states_small {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (A₀ ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, A₀ ≤ A ∧ 0 < A ∧ ∀ᶠ n in atTop,
      mixedReciprocalCut A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1 < 1/2 ∧
      |K.solution (sequence n)
        (mixedReciprocalCut A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1)| < ε ∧
      |K.solution (sequence n)
        (1-mixedReciprocalCut A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1)| < ε := by
  obtain ⟨r,D,hr,hrS,hD,hstate,hdecay⟩ := mixed_damped_original_decay C hdamp working
  have hfixed := (mixedDampedCutError_tendsto r D S.fastLower S.fastLower_positive).eventually
    (gt_mem_nhds (half_pos hε))
  obtain ⟨A,hA₀,hA,hsmall⟩ := ((eventually_ge_atTop A₀).and
    ((eventually_gt_atTop (0 : ℝ)).and hfixed)).exists
  have hclock := (mixedDampedClockError_tendsto r D S.fastLower S.fastLower_positive _ _
    largeL largeW).eventually (gt_mem_nhds (half_pos hε))
  have hcut := (mixedReciprocalCut_tendsto A _ _ largeL largeW).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨A,hA₀,hA,?_⟩
  filter_upwards [hclock,hcut] with n hn hs
  have had := (C.admitted _).mp (admitted n)
  have hb := mixed_damped_cut_error_bounds (K.solution (sequence n)) r D S.fastLower A
    (C.layout (sequence n)).1 (C.layout (sequence n)).2.1 hr.le hD S.fastLower_positive
    hA.le had.1 had.2.1 hs.le (hdecay _ (admitted n))
  exact ⟨hs,by linarith only [hb.1,hsmall,hn],by linarith only [hb.2,hsmall,hn]⟩

end Hilbert16.RawPackets
