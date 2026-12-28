import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.StripOperation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
/-! # Fixed ordinary endpoint strips at an infinite additive ratio

Both endpoint operations retain the full original independent arguments on
one subsequence. The action-length guard follows from the old admission and
the divergent ratio, without a large inner-clock requirement.
Source: 10-terminal.tex:517–533,890–945,973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- The old admitted infinite-ratio family supplies both independent
ordinary endpoint operations for every fixed nonnegative strip length. -/
theorem infinite_ratio_endpoint_pair_operations {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ (σ : ℕ → ℕ) (leftOp rightOp : BoundedAnalyticOperation (segmentCount S)),
      StrictMono σ ∧
      Tendsto (fun n => segmentPoint C (x (σ n)) 0 0 T) atTop (𝓝 leftOp.center) ∧
      Tendsto (fun n => segmentPoint C (x (σ n)) 0
        (additiveBActionLength C (x (σ n)) - T) T) atTop (𝓝 rightOp.center) ∧
      (∀ op ∈ [leftOp, rightOp], ∀ y ∈ K.domain, ∀ u : ℝ,
        0 ≤ u → u + T ≤ additiveBActionLength C y →
        segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
        op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T)) := by
  have hclock := additive_infinite_ratio_clock_margins
    (fun n => (C.layout (x n)).1) (fun n => (C.layout (x n)).2.1)
    C.threshold C.threshold_large (fun n => ((C.admitted _).mp (hx n)).1) hratio
  have hfit : ∀ᶠ n in atTop, 2 * T ≤ additiveBActionLength C (x n) :=
    hclock.2.1.eventually_ge_atTop (2 * T)
  obtain ⟨k, hk⟩ := eventually_atTop.mp hfit
  let x₀ := fun n => x (n + k)
  have hshift : StrictMono (fun n : ℕ => n + k) := by
    intro i j hij
    exact Nat.add_lt_add_right hij k
  have hx₀ : ∀ n, x₀ n ∈ K.domain := fun n => hx _
  have hfit₀ : ∀ n, 2 * T ≤ additiveBActionLength C (x₀ n) :=
    fun n => hk (n + k) (by omega)
  obtain ⟨σ, leftOp, hσ, hleft, hleftId⟩ := fixed_strip_operation C workingRoom x₀ hx₀
    (fun _ => 0) (fun _ => le_rfl) T hT (fun n => by linarith only [hfit₀ n, hT])
  let x₁ := fun n => x₀ (σ n)
  obtain ⟨τ, rightOp, hτ, hright, hrightId⟩ := fixed_strip_operation C workingRoom x₁
    (fun n => hx₀ _) (fun n => additiveBActionLength C (x₁ n) - T)
    (fun n => by dsimp only [x₁]; linarith only [hfit₀ (σ n), hT]) T hT
    (fun n => by linarith)
  refine ⟨fun n => σ (τ n) + k, leftOp, rightOp, hshift.comp (hσ.comp hτ), ?_, hright, ?_⟩
  · exact hleft.comp hτ.tendsto_atTop
  · intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · exact hleftId
    · exact hrightId

end Hilbert16.RawPackets.AdditiveBActionNormalization
