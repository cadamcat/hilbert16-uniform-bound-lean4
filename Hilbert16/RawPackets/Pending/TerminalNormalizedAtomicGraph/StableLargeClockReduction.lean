import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableBoundaryReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Source-backed stable boundary reduction from original arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The certificate itself supplies compactness of the nonclock arguments.
Thus a divergent original stable clock produces a complete finite boundary
reduction, including all old independent jets and actual source-backed
normalized call data, without supplied limiting parameters or libraries.
Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem stable_large_clock_source_reduction {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  let box : Set (ℝ × Space S.ordinaryDimension) :=
    Metric.closedBall 0 C.amplitude ×ˢ Metric.closedBall S.parameterCenter C.parameterSlack
  have compact : IsCompact box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have inside (n : ℕ) : (C.layout (sequence n)).2 ∈ box := by
    have hn := (C.admitted _).mp (admitted n)
    constructor
    · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hn.2.1.le
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact hn.2.2.le
  obtain ⟨p, hp, σ, hσ, hlimit⟩ := compact.tendsto_subseq inside
  have hi : Tendsto (fun n => (C.layout (sequence (σ n))).2.1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlimit
  have hpar : Tendsto (fun n => (C.layout (sequence (σ n))).2.2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hlimit
  obtain ⟨B, hcount, hsources, hregimes⟩ := stable_large_clock_boundary_reduction C
    (fun n => sequence (σ n)) (fun n => admitted (σ n)) (large.comp hσ.tendsto_atTop)
    p.1 p.2 hi hpar words
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := σ ∘ B.subsequence
    strictMono := hσ.comp B.strictMono
    rewriting := B.rewriting
    admissible := B.admissible
    alternative := B.alternative }
  exact ⟨R, hcount, hsources, hregimes⟩

end Hilbert16.RawPackets
