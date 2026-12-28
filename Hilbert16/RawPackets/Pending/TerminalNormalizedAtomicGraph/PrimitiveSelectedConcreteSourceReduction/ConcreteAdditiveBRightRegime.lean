import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBRightAdmission
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Concrete plan on the right call regime

The admitted right kernel keeps its concrete plan through the strict
limit of its nonclock arguments and the divergent rate.
Source: 10-terminal.tex:973–1029; 11-counting.tex:734–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem InfiniteRatioCenterData.right_kernel_regime_with_forwardPlan
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {x : ℕ → Space a} (D : InfiniteRatioCenterData C x) (hx : ∀ n, x n ∈ K.domain)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (k : ℕ) (hk : 2 ≤ k) (Tmin : ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ,
      ∃ (R : SegmentFieldRoom S D.reference (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)
        (Q : SegmentKernel R), PrimitiveLibraryForwardPlanSources Q.library ∧
        ∃ T : ℝ, Tmin ≤ T ∧ 0 < T ∧
        Tendsto (fun n => rightActionLength C (x (D.subsequence (σ n))) k T) atTop atTop ∧
        Tendsto (fun n => rightParameters C (x (D.subsequence (σ n))) k T) atTop
          (𝓝 (normalCenter S (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)) ∧
        Nonempty (LargeTerminalCallRoom Q.call (fun n =>
          segmentPoint C (x (D.subsequence (σ n))) D.reference
            (rightStart C (x (D.subsequence (σ n))) k)
            (rightActionLength C (x (D.subsequence (σ n))) k T))) ∧
        ∀ᶠ n in atTop,
          let old := x (D.subsequence (σ n))
          T ≤ rightStart C old k ∧ rightStart C old k ≤ additiveBActionLength C old - T ∧
          segmentPoint C old D.reference (rightStart C old k) (rightActionLength C old k T) ∈ Q.room.domain ∧
          (∀ u ∈ Icc T (additiveBActionLength C old - T),
            let (q, Q₀, δ₀, _, e, d, _, _) := C.layout old
            let v := additiveBActionPoint C old u
            |additiveBActionState C old u - D.reference| < Q.room.inRad / 2 ∧
            ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < Q.room.amp / 2 ∧
            ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀ v d‖ < Q.room.amp / 2) ∧
          Q.room.kernel.transfer (segmentPoint C old D.reference
            (rightStart C old k) (rightActionLength C old k T)) =
            additiveBActionState C old (additiveBActionLength C old - T) - D.reference := by
  obtain ⟨σ, hσ, M, R, Q, hQ, T, hTmin, hT, hc, hp, had⟩ :=
    D.right_kernel_admission_with_forwardPlan hx hr k hk Tmin
  let z := fun n => segmentPoint C (x (D.subsequence (σ n))) D.reference
    (rightStart C (x (D.subsequence (σ n))) k)
    (rightActionLength C (x (D.subsequence (σ n))) k T)
  have hclock : Tendsto (fun n => (layerEquiv _ _ _ (z n)).1) atTop atTop := by
    simpa only [z, segmentPoint_layout, segmentLayout] using hc
  have hparameter : Tendsto (fun n => (layerEquiv _ _ _ (z n)).2.2.2.2) atTop
      (𝓝 (normalCenter S (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)) := by
    simpa only [z, segmentPoint_layout, right_segment_parameters] using hp
  have hbounded : ∀ᶠ n in atTop,
      ‖(layerEquiv _ _ _ (z n)).2.1‖ ≤ Q.room.amp / 2 ∧
      ‖(layerEquiv _ _ _ (z n)).2.2.1‖ ≤ Q.room.amp / 2 ∧
      |(layerEquiv _ _ _ (z n)).2.2.2.1| ≤ Q.room.inRad / 2 := by
    filter_upwards [had] with n hn
    let old := x (D.subsequence (σ n))
    have hs := hn.2.2.2.1 (rightStart C old k) ⟨hn.1, hn.2.1⟩
    have he := hn.2.2.2.1 (additiveBActionLength C old - T) ⟨hn.1.trans hn.2.1, le_rfl⟩
    have hsum : rightStart C old k + rightActionLength C old k T = additiveBActionLength C old - T := by
      unfold rightActionLength
      ring
    dsimp only [old] at hsum hs he
    simpa only [z, segmentPoint_layout, segmentLayout, hsum] using
      And.intro hs.2.1.le (And.intro he.2.2.le hs.1.le)
  obtain ⟨τ, hτ, hroom⟩ := Q.subsequence_room z hclock hparameter hbounded
  refine ⟨fun n => σ (τ n), hσ.comp hτ, M, R, Q, hQ, T, hTmin, hT, ?_, ?_, hroom, ?_⟩
  · simpa only [Function.comp_apply] using! hc.comp hτ.tendsto_atTop
  · simpa only [Function.comp_apply] using! hp.comp hτ.tendsto_atTop
  · exact hτ.tendsto_atTop.eventually had

theorem InfiniteRatioCenterData.right_kernel_regime_with_concretePlan
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {x : ℕ → Space a} (D : InfiniteRatioCenterData C x) (hx : ∀ n, x n ∈ K.domain)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (k : ℕ) (hk : 2 ≤ k) (Tmin : ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ,
      ∃ (R : SegmentFieldRoom S D.reference (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)
        (Q : SegmentKernel R), PrimitiveLibraryConcretePlanSources Q.library ∧
        ∃ T : ℝ, Tmin ≤ T ∧ 0 < T ∧
        Tendsto (fun n => rightActionLength C (x (D.subsequence (σ n))) k T) atTop atTop ∧
        Tendsto (fun n => rightParameters C (x (D.subsequence (σ n))) k T) atTop
          (𝓝 (normalCenter S (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)) ∧
        Nonempty (LargeTerminalCallRoom Q.call (fun n =>
          segmentPoint C (x (D.subsequence (σ n))) D.reference
            (rightStart C (x (D.subsequence (σ n))) k)
            (rightActionLength C (x (D.subsequence (σ n))) k T))) ∧
        ∀ᶠ n in atTop,
          let old := x (D.subsequence (σ n))
          T ≤ rightStart C old k ∧ rightStart C old k ≤ additiveBActionLength C old - T ∧
          segmentPoint C old D.reference (rightStart C old k) (rightActionLength C old k T) ∈ Q.room.domain ∧
          (∀ u ∈ Icc T (additiveBActionLength C old - T),
            let (q, Q₀, δ₀, _, e, d, _, _) := C.layout old
            let v := additiveBActionPoint C old u
            |additiveBActionState C old u - D.reference| < Q.room.inRad / 2 ∧
            ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < Q.room.amp / 2 ∧
            ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀ v d‖ < Q.room.amp / 2) ∧
          Q.room.kernel.transfer (segmentPoint C old D.reference
            (rightStart C old k) (rightActionLength C old k T)) =
            additiveBActionState C old (additiveBActionLength C old - T) - D.reference := by
  obtain ⟨σ, hσ, M, R, Q, hQ, hrest⟩ := D.right_kernel_regime_with_forwardPlan hx hr k hk Tmin
  exact ⟨σ, hσ, M, R, Q, hQ.concretePlans, hrest⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
