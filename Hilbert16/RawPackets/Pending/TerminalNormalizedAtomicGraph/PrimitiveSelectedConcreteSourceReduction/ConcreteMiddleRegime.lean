import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMiddleAdmission
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # A normalized regime on the actual original middle passage

The same kernel and source library selected before the endpoint cuts
receive a strict ordinary limit and a full independent clock chamber.
Source: 10-terminal.tex:530–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli
open scoped Topology

/-- Original finite-ratio additive data construct a normalized middle call
with its actual states, both signed endpoint profiles and canonical sources.
The ordinary ball and clock chamber apply to independent arguments. -/
theorem middle_kernel_forward_regime {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (ratio : ℝ) (hratio : Tendsto (fun n => additiveBActionLength C (x n) /
      (C.layout (x n)).1) atTop (𝓝 ratio)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (reference : ℝ) (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ : ℝ)
        (R : SegmentFieldRoom S reference χ η δ ratio) (Q : SegmentKernel R) (T : ℝ),
        PrimitiveLibraryForwardPlanSources Q.library ∧
        0 < T ∧
        Tendsto (fun n => additiveBActionLength C (x (σ n)) - 2 * T) atTop atTop ∧
        Tendsto (fun n => middleParameters C (x (σ n)) T) atTop
          (𝓝 (normalCenter S χ η δ ratio)) ∧
        Nonempty (LargeTerminalCallRoom Q.call (fun n =>
          segmentPoint C (x (σ n)) reference T (additiveBActionLength C (x (σ n)) - 2 * T))) ∧
        ∀ᶠ n in atTop,
          2 * T < additiveBActionLength C (x (σ n)) ∧
          segmentPoint C (x (σ n)) reference T
            (additiveBActionLength C (x (σ n)) - 2 * T) ∈ Q.room.domain ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            |additiveBActionState C (x (σ n))
                (T + (additiveBActionLength C (x (σ n)) - 2 * T) * t) - reference| <
              R.spec.base.stateBound) ∧
          (∀ u ∈ Icc T (additiveBActionLength C (x (σ n)) - T),
            let (q, Q₀, δ₀, _, e, d, _, _) := C.layout (x (σ n))
            let v := additiveBActionPoint C (x (σ n)) u
            |additiveBActionState C (x (σ n)) u - reference| < Q.room.inRad / 2 ∧
            ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < Q.room.amp / 2 ∧
            ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀ v d‖ < Q.room.amp / 2) ∧
          Q.room.kernel.transfer (segmentPoint C (x (σ n)) reference T
            (additiveBActionLength C (x (σ n)) - 2 * T)) =
              additiveBActionState C (x (σ n))
                (additiveBActionLength C (x (σ n)) - T) - reference := by
  obtain ⟨σ, hσ, reference, χ, η, δ, R, Q, T, hQ, hT, hrate, hp, hm⟩ :=
    middle_kernel_forward_admission C workingRoom x hx hq ratio hratio
  let z := fun n => segmentPoint C (x (σ n)) reference T
    (additiveBActionLength C (x (σ n)) - 2 * T)
  have hzclock : Tendsto (fun n => (layerEquiv _ _ _ (z n)).1) atTop atTop := by
    simpa only [z, segmentPoint_layout, segmentLayout] using hrate
  have hzparameter : Tendsto (fun n => (layerEquiv _ _ _ (z n)).2.2.2.2) atTop
      (𝓝 (normalCenter S χ η δ ratio)) := by
    simpa only [z, segmentPoint_layout, middle_segment_parameters] using hp
  have hzbounded : ∀ᶠ n in atTop,
      ‖(layerEquiv _ _ _ (z n)).2.1‖ ≤ Q.room.amp / 2 ∧
      ‖(layerEquiv _ _ _ (z n)).2.2.1‖ ≤ Q.room.amp / 2 ∧
      |(layerEquiv _ _ _ (z n)).2.2.2.1| ≤ Q.room.inRad / 2 := by
    filter_upwards [hm] with n hn
    have hs := hn.2.2.2.1 T (show T ∈ Icc T (additiveBActionLength C (x (σ n)) - T) from
      ⟨le_rfl, by linarith only [hn.1]⟩)
    have he := hn.2.2.2.1 (additiveBActionLength C (x (σ n)) - T)
      (show additiveBActionLength C (x (σ n)) - T ∈
        Icc T (additiveBActionLength C (x (σ n)) - T) from
          ⟨by linarith only [hn.1], le_rfl⟩)
    have hsum : T + (additiveBActionLength C (x (σ n)) - 2 * T) =
        additiveBActionLength C (x (σ n)) - T := by ring
    simpa only [z, segmentPoint_layout, segmentLayout, hsum] using
      And.intro hs.2.1.le (And.intro he.2.2.le hs.1.le)
  obtain ⟨τ, hτ, hroom⟩ := Q.subsequence_room z hzclock hzparameter hzbounded
  refine ⟨fun n => σ (τ n), hσ.comp hτ, reference, χ, η, δ, R, Q, T, hQ, hT, ?_, ?_, hroom, ?_⟩
  · simpa only [Function.comp_apply] using! hrate.comp hτ.tendsto_atTop
  · simpa only [Function.comp_apply] using! hp.comp hτ.tendsto_atTop
  · exact hτ.tendsto_atTop.eventually hm

theorem middle_kernel_concrete_regime {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (ratio : ℝ) (hratio : Tendsto (fun n => additiveBActionLength C (x n) /
      (C.layout (x n)).1) atTop (𝓝 ratio)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (reference : ℝ) (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ : ℝ)
        (R : SegmentFieldRoom S reference χ η δ ratio) (Q : SegmentKernel R) (T : ℝ),
        PrimitiveLibraryConcretePlanSources Q.library ∧
        0 < T ∧
        Tendsto (fun n => additiveBActionLength C (x (σ n)) - 2 * T) atTop atTop ∧
        Tendsto (fun n => middleParameters C (x (σ n)) T) atTop
          (𝓝 (normalCenter S χ η δ ratio)) ∧
        Nonempty (LargeTerminalCallRoom Q.call (fun n =>
          segmentPoint C (x (σ n)) reference T (additiveBActionLength C (x (σ n)) - 2 * T))) ∧
        ∀ᶠ n in atTop,
          2 * T < additiveBActionLength C (x (σ n)) ∧
          segmentPoint C (x (σ n)) reference T
            (additiveBActionLength C (x (σ n)) - 2 * T) ∈ Q.room.domain ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            |additiveBActionState C (x (σ n))
                (T + (additiveBActionLength C (x (σ n)) - 2 * T) * t) - reference| <
              R.spec.base.stateBound) ∧
          (∀ u ∈ Icc T (additiveBActionLength C (x (σ n)) - T),
            let (q, Q₀, δ₀, _, e, d, _, _) := C.layout (x (σ n))
            let v := additiveBActionPoint C (x (σ n)) u
            |additiveBActionState C (x (σ n)) u - reference| < Q.room.inRad / 2 ∧
            ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < Q.room.amp / 2 ∧
            ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀ v d‖ < Q.room.amp / 2) ∧
          Q.room.kernel.transfer (segmentPoint C (x (σ n)) reference T
            (additiveBActionLength C (x (σ n)) - 2 * T)) =
              additiveBActionState C (x (σ n))
                (additiveBActionLength C (x (σ n)) - T) - reference := by
  obtain ⟨σ, hσ, reference, χ, η, δ, R, Q, T, hQ, hrest⟩ :=
    middle_kernel_forward_regime C workingRoom x hx hq ratio hratio
  exact ⟨σ, hσ, reference, χ, η, δ, R, Q, T, hQ.concretePlans, hrest⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
