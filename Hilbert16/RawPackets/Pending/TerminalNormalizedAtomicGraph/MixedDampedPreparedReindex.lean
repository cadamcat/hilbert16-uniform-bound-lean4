import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedStateSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalEndpointLimits
/-! # Subsequence selection with one fixed damped mixed source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem MixedReciprocalEndpointRegime.reindex {A : ℝ} {L W : ℕ → ℝ}
    (h : MixedReciprocalEndpointRegime A L W) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    MixedReciprocalEndpointRegime A (L ∘ σ) (W ∘ σ) := by
  rcases h with ⟨l,w,hl,hw⟩ | ⟨hl,hw⟩ | ⟨hl,hw⟩
  · exact Or.inl ⟨l,w,hl.comp hσ.tendsto_atTop,hw.comp hσ.tendsto_atTop⟩
  · exact Or.inr (Or.inl ⟨hl.comp hσ.tendsto_atTop,hw.comp hσ.tendsto_atTop⟩)
  · exact Or.inr (Or.inr ⟨hl.comp hσ.tendsto_atTop,hw.comp hσ.tendsto_atTop⟩)

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

/-- Subsequences retain the literal source, cut, independent profiles
and ordinary center. Source: 11-counting.tex:724–778,838–871. -/
def MixedDampedPreparedSource.reindex (V : MixedDampedPreparedSource C sequence limit)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : MixedDampedPreparedSource C (sequence ∘ σ) limit where
  parameter_bound := V.parameter_bound
  source := V.source
  cut := V.cut
  cut_positive := V.cut_positive
  amplitude_margin := V.amplitude_margin
  parameter_converges := V.parameter_converges.comp hσ.tendsto_atTop
  parameter_margin := hσ.tendsto_atTop.eventually V.parameter_margin
  profiles := V.profiles
  cut_converges := V.cut_converges.comp hσ.tendsto_atTop
  middle_length_large := V.middle_length_large.comp hσ.tendsto_atTop
  middle_damping_large := V.middle_damping_large.comp hσ.tendsto_atTop
  endpoint_regime := V.endpoint_regime.reindex σ hσ

theorem MixedDampedPreparedSource.reindex_source (V : MixedDampedPreparedSource C sequence limit)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : (V.reindex σ hσ).source = V.source := rfl

theorem MixedDampedPreparedSource.reindex_cut (V : MixedDampedPreparedSource C sequence limit)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : (V.reindex σ hσ).cut = V.cut := rfl

theorem MixedDampedPreparedSource.reindex_state_margins
    (V : MixedDampedPreparedSource C sequence limit) (h : MixedDampedCutStateMargins C V)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : MixedDampedCutStateMargins C (V.reindex σ hσ) :=
  hσ.tendsto_atTop.eventually h

theorem MixedDampedPreparedSource.reindex_whole_middle
    (V : MixedDampedPreparedSource C sequence limit) (h : V.WholeMiddle)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : (V.reindex σ hσ).WholeMiddle := h

end Hilbert16.RawPackets
