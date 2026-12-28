import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRoomRestriction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRegimePair
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBRightRegime
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Concrete plan on both finite-inner regimes

The right kernel keeps its concrete plan. Compact selection preserves
that plan together with both independent call rooms.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem InfiniteRatioCenterData.central_right_regimes_with_forwardPlan
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {x : ℕ → Space a} (D : InfiniteRatioCenterData C x) (Qc : ResidualSourceKernel D.spec)
    (hx : ∀ n, x n ∈ K.domain) (ell : ℝ) (hell : 1 < ell)
    (hc : Tendsto (fun n => (C.layout (x n)).1) atTop (𝓝 ell))
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ,
      ∃ (R : SegmentFieldRoom S D.reference (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)
        (Qr : SegmentKernel R), PrimitiveLibraryForwardPlanSources Qr.library ∧
        ∃ T : ℝ, 0 < T ∧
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
  obtain ⟨k, hk, T₀, _, hcentral⟩ := D.central_fraction_admission Qc hx ell hell hc hr
  let ε := min (Qc.certificate.inputRadius / 2) (Qc.certificate.amplitude / 2)
  obtain ⟨Tc, _, hmiddle⟩ := D.middle ε
    (lt_min (half_pos Qc.certificate.inputRadius_positive) (half_pos Qc.certificate.amplitude_positive))
  obtain ⟨σ, hσ, M, R, Qr, hQr, T, hTmin, hT, _, _, ⟨hroomr⟩, hright⟩ :=
    D.right_kernel_regime_with_forwardPlan hx hr k hk (max T₀ Tc)
  have hTT₀ : T₀ ≤ T := (le_max_left _ _).trans hTmin
  have hTTc : Tc ≤ T := (le_max_right _ _).trans hTmin
  let seq := fun n => x (D.subsequence (σ n))
  let zc := fun n => reanchoredPoint (S := S) C (seq n) T (rightStart C (seq n) k - T)
  have hm := D.strictMono.comp hσ
  obtain ⟨B, _, hB, hgap, hratio⟩ := central_clock_limits C seq (fun n => hx _)
    ell hell (hc.comp hm.tendsto_atTop) (hr.comp hm.tendsto_atTop) k hk T hT.le
  have hl (n : ℕ) : Qc.certificate.layout (zc n) =
      reanchoredLayout C (seq n) T (rightStart C (seq n) k - T) := by
    rw [Qc.layout]
    exact reanchoredPoint_layout (S := S) C (seq n) T (rightStart C (seq n) k - T)
  have hcentralσ := hσ.tendsto_atTop.eventually (hcentral T hTT₀)
  have hb : ∀ᶠ n in atTop, CentralInterior Qc (zc n) ∧ (Qc.certificate.layout (zc n)).1 ≤ B := by
    filter_upwards [hcentralσ, hB] with n hn hbn
    refine ⟨hn.2.2.1, ?_⟩
    rw [hl]
    exact hbn
  have hg : Tendsto (fun n => (Qc.certificate.layout (zc n)).2.1 -
      4 * (Qc.certificate.layout (zc n)).1) atTop atTop := by
    simpa only [hl] using hgap
  have hr' : Tendsto (fun n => (Qc.certificate.layout (zc n)).2.1 /
      (Qc.certificate.layout (zc n)).1) atTop atTop := by
    simpa only [hl] using hratio
  obtain ⟨τ, hτ, hroomc⟩ := Qc.subsequence_room zc B hb hg hr'
  refine ⟨k, hk, fun n => σ (τ n), hσ.comp hτ, M, R, Qr, hQr, T, hT,
    hroomc, ⟨Qr.restrict_room hroomr τ hτ⟩, ?_⟩
  filter_upwards [hτ.tendsto_atTop.eventually hcentralσ,
    hτ.tendsto_atTop.eventually hright,
    (hσ.comp hτ).tendsto_atTop.eventually hmiddle] with n hcn hrn hmn
  let old := x (D.subsequence (σ (τ n)))
  let yc := reanchoredPoint (S := S) C old T (rightStart C old k - T)
  let yr := segmentPoint C old D.reference (rightStart C old k) (rightActionLength C old k T)
  have hcstate : Qc.kernel.transfer yc = additiveBActionState C old (rightStart C old k) := hcn.2.2.2.2
  refine ⟨hrn.1, hrn.2.1, hcn.2.2.1, hcn.2.2.2.1, hrn.2.2.1,
    hcstate, hrn.2.2.2.2, ?_, ?_⟩
  · rw [hcstate]
    exact congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.2.1)
      (segmentPoint_layout C old D.reference (rightStart C old k) (rightActionLength C old k T))
  · intro u hu
    have huc : u ∈ Icc Tc (additiveBActionLength C old - Tc) :=
      ⟨hTTc.trans hu.1, by linarith only [hu.2, hTTc]⟩
    have h := hmn.2 u huc
    exact ⟨⟨h.1.trans_le (min_le_left _ _), h.2.1.trans_le (min_le_right _ _),
      h.2.2.trans_le (min_le_right _ _)⟩, hrn.2.2.2.1 u hu⟩

theorem InfiniteRatioCenterData.central_right_regimes_with_concretePlan
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {x : ℕ → Space a} (D : InfiniteRatioCenterData C x) (Qc : ResidualSourceKernel D.spec)
    (hx : ∀ n, x n ∈ K.domain) (ell : ℝ) (hell : 1 < ell)
    (hc : Tendsto (fun n => (C.layout (x n)).1) atTop (𝓝 ell))
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ,
      ∃ (R : SegmentFieldRoom S D.reference (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)
        (Qr : SegmentKernel R), PrimitiveLibraryConcretePlanSources Qr.library ∧
        ∃ T : ℝ, 0 < T ∧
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
    D.central_right_regimes_with_forwardPlan Qc hx ell hell hc hr
  exact ⟨k, hk, σ, hσ, M, R, Qr, hQr.concretePlans, hrest⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
