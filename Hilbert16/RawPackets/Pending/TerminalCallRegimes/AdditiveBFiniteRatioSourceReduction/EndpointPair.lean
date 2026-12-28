import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointOperation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Two ordinary endpoint operations on one original subsequence

Both cuts have the same fixed action length. Successive compact selections
retain the original internal states and all independent controls.
Source: 10-terminal.tex:530–555,890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

theorem endpoint_pair_operations {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (T : ℝ) (hT : 0 ≤ T)
    (hfit : ∀ᶠ n in atTop, 2 * T ≤ additiveBActionLength C (x n)) :
    ∃ (σ : ℕ → ℕ) (leftOp rightOp : BoundedAnalyticOperation (segmentCount S)),
      StrictMono σ ∧
      Tendsto (fun n => segmentPoint C (x (σ n)) 0 0 T) atTop (𝓝 leftOp.center) ∧
      Tendsto (fun n => segmentPoint C (x (σ n)) 0
        (additiveBActionLength C (x (σ n)) - T) T) atTop (𝓝 rightOp.center) ∧
      (∀ op ∈ [leftOp, rightOp], ∀ y ∈ K.domain, ∀ u : ℝ,
        0 ≤ u → u + T ≤ additiveBActionLength C y →
        segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
        op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T)) := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hfit
  let x₀ := fun n => x (n + k)
  have hshift : StrictMono (fun n : ℕ => n + k) := by
    intro i j hij
    exact Nat.add_lt_add_right hij k
  have hx₀ : ∀ n, x₀ n ∈ K.domain := fun n => hx _
  have hq₀ : Tendsto (fun n => (C.layout (x₀ n)).1) atTop atTop :=
    hq.comp hshift.tendsto_atTop
  have hfit₀ : ∀ n, 2 * T ≤ additiveBActionLength C (x₀ n) :=
    fun n => hk (n + k) (by omega)
  obtain ⟨σ, leftOp, hσ, hleft, hleftId⟩ := endpoint_strip_operation C workingRoom x₀ hx₀ hq₀
    (fun _ => 0) (fun _ => le_rfl) T hT (fun n => by linarith only [hfit₀ n, hT])
  let x₁ := fun n => x₀ (σ n)
  have hq₁ : Tendsto (fun n => (C.layout (x₁ n)).1) atTop atTop :=
    hq₀.comp hσ.tendsto_atTop
  obtain ⟨τ, rightOp, hτ, hright, hrightId⟩ := endpoint_strip_operation C workingRoom x₁
    (fun n => hx₀ _) hq₁ (fun n => additiveBActionLength C (x₁ n) - T)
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
