import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRoomRestriction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRestriction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.EndpointRegimePair
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBCentralRegimes
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Concrete plan on the endpoint regime pair

Both fixed strips and both source calls keep the original subsequence.
The right kernel still carries its concrete plan.
Source: 10-terminal.tex:517–533,890–945,973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem InfiniteRatioCenterData.endpoint_central_right_regimes_with_forwardPlan
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {x : ℕ → Space a} (D : InfiniteRatioCenterData C x) (Qc : ResidualSourceKernel D.spec)
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (hx : ∀ n, x n ∈ K.domain) (ell : ℝ) (hell : 1 < ell)
    (hc : Tendsto (fun n => (C.layout (x n)).1) atTop (𝓝 ell))
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ,
      ∃ (R : SegmentFieldRoom S D.reference (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)
        (Qr : SegmentKernel R), PrimitiveLibraryForwardPlanSources Qr.library ∧
        ∃ T : ℝ, 0 < T ∧
        ∃ leftOp rightOp : BoundedAnalyticOperation (segmentCount S),
        Tendsto (fun n => segmentPoint C (x (D.subsequence (σ n))) 0 0 T)
          atTop (𝓝 leftOp.center) ∧
        Tendsto (fun n => segmentPoint C (x (D.subsequence (σ n))) 0
          (additiveBActionLength C (x (D.subsequence (σ n))) - T) T)
          atTop (𝓝 rightOp.center) ∧
        (∀ op ∈ [leftOp, rightOp], ∀ y ∈ K.domain, ∀ u : ℝ,
          0 ≤ u → u + T ≤ additiveBActionLength C y →
          segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
          op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T)) ∧
        Nonempty (LargeTerminalCallRoom Qc.call (fun n =>
          reanchoredPoint (S := S) C (x (D.subsequence (σ n))) T
            (rightStart C (x (D.subsequence (σ n))) k - T))) ∧
        Nonempty (LargeTerminalCallRoom Qr.call (fun n =>
          segmentPoint C (x (D.subsequence (σ n))) D.reference
            (rightStart C (x (D.subsequence (σ n))) k)
            (rightActionLength C (x (D.subsequence (σ n))) k T))) ∧
        ∀ᶠ n in atTop,
          let old := x (D.subsequence (σ n))
          let yc := reanchoredPoint (S := S) C old T (rightStart C old k - T)
          let yr := segmentPoint C old D.reference (rightStart C old k) (rightActionLength C old k T)
          T ≤ rightStart C old k ∧ rightStart C old k ≤ additiveBActionLength C old - T ∧
          CentralInterior Qc yc ∧ yc ∈ Qc.kernel.domain ∧ yr ∈ Qr.room.domain ∧
          Qc.kernel.transfer yc = additiveBActionState C old (rightStart C old k) ∧
          Qr.room.kernel.transfer yr = additiveBActionState C old (additiveBActionLength C old - T) - D.reference ∧
          layerInput S.left.count S.right.count (parameterCount S) yr = Qc.kernel.transfer yc - D.reference ∧
          ∀ u ∈ Icc T (additiveBActionLength C old - T),
            let (q, Q₀, δ₀, _, e, d, _, _) := C.layout old
            let v := additiveBActionPoint C old u
            (|additiveBActionState C old u - D.reference| < Qc.certificate.inputRadius / 2 ∧
              ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < Qc.certificate.amplitude / 2 ∧
              ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀ v d‖ < Qc.certificate.amplitude / 2) ∧
            (|additiveBActionState C old u - D.reference| < Qr.room.inRad / 2 ∧
              ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < Qr.room.amp / 2 ∧
              ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀ v d‖ < Qr.room.amp / 2) := by
  obtain ⟨k, hk, σ, hσ, M, R, Qr, hQr, T, hT, ⟨hroomc⟩, ⟨hroomr⟩, hpair⟩ :=
    D.central_right_regimes_with_forwardPlan Qc hx ell hell hc hr
  let seq := fun n => x (D.subsequence (σ n))
  obtain ⟨τ, leftOp, rightOp, hτ, hleft, hright, hid⟩ :=
    infinite_ratio_endpoint_pair_operations C working seq (fun n => hx _)
      (hr.comp (D.strictMono.comp hσ).tendsto_atTop) T hT.le
  exact ⟨k, hk, fun n => σ (τ n), hσ.comp hτ, M, R, Qr, hQr, T, hT,
    leftOp, rightOp, hleft, hright, hid,
    ⟨Qc.restrict_room hroomc τ hτ⟩, ⟨Qr.restrict_room hroomr τ hτ⟩,
    hτ.tendsto_atTop.eventually hpair⟩

theorem InfiniteRatioCenterData.endpoint_central_right_regimes_with_concretePlan
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {x : ℕ → Space a} (D : InfiniteRatioCenterData C x) (Qc : ResidualSourceKernel D.spec)
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (hx : ∀ n, x n ∈ K.domain) (ell : ℝ) (hell : 1 < ell)
    (hc : Tendsto (fun n => (C.layout (x n)).1) atTop (𝓝 ell))
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ,
      ∃ (R : SegmentFieldRoom S D.reference (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)
        (Qr : SegmentKernel R), PrimitiveLibraryConcretePlanSources Qr.library ∧
        ∃ T : ℝ, 0 < T ∧
        ∃ leftOp rightOp : BoundedAnalyticOperation (segmentCount S),
        Tendsto (fun n => segmentPoint C (x (D.subsequence (σ n))) 0 0 T)
          atTop (𝓝 leftOp.center) ∧
        Tendsto (fun n => segmentPoint C (x (D.subsequence (σ n))) 0
          (additiveBActionLength C (x (D.subsequence (σ n))) - T) T)
          atTop (𝓝 rightOp.center) ∧
        (∀ op ∈ [leftOp, rightOp], ∀ y ∈ K.domain, ∀ u : ℝ,
          0 ≤ u → u + T ≤ additiveBActionLength C y →
          segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
          op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T)) ∧
        Nonempty (LargeTerminalCallRoom Qc.call (fun n =>
          reanchoredPoint (S := S) C (x (D.subsequence (σ n))) T
            (rightStart C (x (D.subsequence (σ n))) k - T))) ∧
        Nonempty (LargeTerminalCallRoom Qr.call (fun n =>
          segmentPoint C (x (D.subsequence (σ n))) D.reference
            (rightStart C (x (D.subsequence (σ n))) k)
            (rightActionLength C (x (D.subsequence (σ n))) k T))) ∧
        ∀ᶠ n in atTop,
          let old := x (D.subsequence (σ n))
          let yc := reanchoredPoint (S := S) C old T (rightStart C old k - T)
          let yr := segmentPoint C old D.reference (rightStart C old k) (rightActionLength C old k T)
          T ≤ rightStart C old k ∧ rightStart C old k ≤ additiveBActionLength C old - T ∧
          CentralInterior Qc yc ∧ yc ∈ Qc.kernel.domain ∧ yr ∈ Qr.room.domain ∧
          Qc.kernel.transfer yc = additiveBActionState C old (rightStart C old k) ∧
          Qr.room.kernel.transfer yr = additiveBActionState C old (additiveBActionLength C old - T) - D.reference ∧
          layerInput S.left.count S.right.count (parameterCount S) yr = Qc.kernel.transfer yc - D.reference ∧
          ∀ u ∈ Icc T (additiveBActionLength C old - T),
            let (q, Q₀, δ₀, _, e, d, _, _) := C.layout old
            let v := additiveBActionPoint C old u
            (|additiveBActionState C old u - D.reference| < Qc.certificate.inputRadius / 2 ∧
              ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < Qc.certificate.amplitude / 2 ∧
              ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀ v d‖ < Qc.certificate.amplitude / 2) ∧
            (|additiveBActionState C old u - D.reference| < Qr.room.inRad / 2 ∧
              ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < Qr.room.amp / 2 ∧
              ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀ v d‖ < Qr.room.amp / 2) := by
  obtain ⟨k, hk, σ, hσ, M, R, Qr, hQr, hrest⟩ :=
    D.endpoint_central_right_regimes_with_forwardPlan Qc working hx ell hell hc hr
  exact ⟨k, hk, σ, hσ, M, R, Qr, hQr.concretePlans, hrest⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
