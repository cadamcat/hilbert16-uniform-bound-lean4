import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargePreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileDecay
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedMiddle
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Divergent boundary sources with a concrete plan

The shifted clock diverges. The undamped factory supplies the concrete
plan, and the fixed cut keeps that source.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a}

theorem mixed_boundary_large_source_forward (D : MixedBoundaryClockData C sequence)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1) atTop atTop) :
    ∃ F : MixedBoundaryLargeSource D limit, PrimitiveLibraryForwardPlanSources F.source.library := by
  obtain ⟨V⟩ := mixed_undamped_original_interior_center C D.undamped working
    (sequence ∘ D.subsequence) (fun n => admitted _) (largeL.comp D.strictMono.tendsto_atTop)
  obtain ⟨hη, hbound⟩ := mixed_original_parameter_limit C sequence admitted limit converges
  obtain ⟨Q, hQ⟩ := mixed_undamped_middle_source_with_forwardPlanSources
    (mixedBoundaryLargeSpec D limit V hbound) rfl
  let σ := fun n => D.subsequence (V.subsequence n)
  let p := fun n => D.arguments (sequence (σ n))
  have hσ : StrictMono σ := D.strictMono.comp V.strictMono
  have hL : Tendsto (fun n => (p n).1) atTop atTop := largeL.comp hσ.tendsto_atTop
  have hW : Tendsto (fun n => (p n).2.1) atTop atTop := largeW.comp V.strictMono.tendsto_atTop
  have hr : Tendsto (fun n => (p n).2.1 / (p n).1) atTop (𝓝 0) :=
    (D.arguments_zero_ratio admitted).comp hσ.tendsto_atTop
  have positive (n : ℕ) : 0 < (p n).1 ∧ 0 < (p n).2.1 := D.arguments_positive (admitted _)
  have he (n : ℕ) : ‖(p n).2.2.1‖ ≤ C.amplitude :=
    ((C.admitted _).mp (admitted _)).2.2.2.2.2.2.2.1.le
  have hd (n : ℕ) : ‖(p n).2.2.2.1‖ ≤ C.amplitude :=
    ((C.admitted _).mp (admitted _)).2.2.2.2.2.2.2.2.1.le
  obtain ⟨Bl, hBl, hleft⟩ := mixed_reciprocal_profiles_eventually_small D.spec.left 0 C.amplitude
    (Q.room.amp / 2) (half_pos Q.room.amp_pos) _ _ (fun n => (p n).2.2.1) positive he hr
      (mixed_rate_growth_of_limit_cases D.spec.left 0 D.zero_rates.nonnegative
        (fun hp => (D.zero_rates.positive hp).1) (fun hz => (D.zero_rates.zero hz).1))
  obtain ⟨Br, hBr, hright⟩ := mixed_reciprocal_profiles_eventually_small D.spec.right 0 C.amplitude
    (Q.room.amp / 2) (half_pos Q.room.amp_pos) _ _ (fun n => (p n).2.2.2.1) positive hd hr
      (mixed_rate_growth_of_limit_cases D.spec.right 0 D.zero_rates.nonnegative
        (fun hp => (D.zero_rates.positive hp).2) (fun hz => (D.zero_rates.zero hz).2))
  obtain ⟨A₀, hA₀, hstates⟩ := V.interior (Q.room.inRad / 2) (half_pos Q.room.inRad_pos)
  let A := max A₀ (max Bl Br)
  have hA₀A : A₀ ≤ A := le_max_left _ _
  have hBlA : Bl ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hBrA : Br ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA : 0 < A := hA₀.trans_le hA₀A
  have hparam := hη.comp hσ.tendsto_atTop
  have hnorm : Tendsto (fun n => ‖(C.layout (sequence (σ n))).2.2.2.2.2 -
      (C.layout limit).2.2.2.2.2‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero] using
      (hparam.sub_const (C.layout limit).2.2.2.2.2).norm
  obtain ⟨hml, hmw⟩ := mixedReciprocalMiddle_large A _ _ positive hL hW
  refine ⟨⟨V, hbound, Q, A, hA, (hleft A hBlA).and (hright A hBrA), ?_, hparam,
    hnorm.eventually (gt_mem_nhds (half_pos Q.room.pSlack_pos)), hr, hml, hmw⟩, hQ⟩
  have hcut := (mixedReciprocalCut_tendsto A _ _ hL hW).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  filter_upwards [hstates, hcut] with n hn hs
  let δ := mixedReciprocalCut A (p n).1 (p n).2.1
  change δ < 1/2 at hs
  have hb := mixedReciprocalCut_bounds A (p n).1 (p n).2.1 hA.le (positive n).1 (positive n).2
  change 0 ≤ δ ∧ A ≤ (p n).1 * δ ∧ A ≤ (p n).2.1 * δ at hb
  refine ⟨hb.1, hs, ?_⟩
  intro t ht
  apply hn t ⟨hb.1.trans ht.1, by linarith only [ht.2, hb.1]⟩
  · exact hA₀A.trans (hb.2.1.trans (mul_le_mul_of_nonneg_left ht.1 (positive n).1.le))
  · exact hA₀A.trans (hb.2.1.trans (mul_le_mul_of_nonneg_left
      (by linarith only [ht.2]) (positive n).1.le))

theorem mixed_boundary_large_source_concrete (D : MixedBoundaryClockData C sequence)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1) atTop atTop) :
    ∃ F : MixedBoundaryLargeSource D limit, PrimitiveLibraryConcretePlanSources F.source.library := by
  obtain ⟨F, forward⟩ := mixed_boundary_large_source_forward D admitted working limit converges largeL largeW
  exact ⟨F, forward.concretePlans⟩

end Hilbert16.RawPackets
