import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteSegmentKernel
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Admission of the actual original middle passage

The limiting controls and reference state determine the independent field,
numerical kernel and source library before the finite endpoint cuts are
chosen. Source: 10-terminal.tex:530–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli
open scoped Topology

/-- The original working room produces an admitted middle call on an
actual source-backed normalized kernel, with the exact original transfer.
The independent kernel is chosen before the cut, and its rate diverges. -/
theorem middle_kernel_forward_admission {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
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
  have hsource := (additiveB_workingRoom_iff_source C).mp workingRoom
  have hratio₀ : 0 ≤ ratio := by
    have h3 : 3 ≤ ratio := ge_of_tendsto hratio
      (Eventually.of_forall fun n => (additiveB_admitted_action_ratio C (hx n)).2.2.le)
    linarith only [h3]
  obtain ⟨τ, hτ, δ₀, χ₀, η₀, hδ₀, hχ₀, hη₀, hδ, hχ, hη⟩ :=
    endpoint_controls_subsequence C hsource x hx
  have hq₁ : Tendsto (fun n => (C.layout (x (τ n))).1) atTop atTop := by
    simpa only [Function.comp_apply] using! hq.comp hτ.tendsto_atTop
  have hr₁ : Tendsto (fun n => additiveBActionLength C (x (τ n)) /
      (C.layout (x (τ n))).1) atTop (𝓝 ratio) := by
    simpa only [Function.comp_apply] using! hratio.comp hτ.tendsto_atTop
  obtain ⟨γ, hγ, reference, href, hmiddle⟩ := additiveB_middle_reference C hsource
    (fun n => x (τ n)) (fun n => hx (τ n)) hq₁ (ratio + 1)
    (hr₁.eventually_le_const (by linarith))
  let y := fun n => x (τ (γ n))
  have hy : ∀ n, y n ∈ K.domain := fun n => hx _
  have hq₂ : Tendsto (fun n => (C.layout (y n)).1) atTop atTop := by
    simpa only [y, Function.comp_apply] using! hq₁.comp hγ.tendsto_atTop
  have hr₂ : Tendsto (fun n => additiveBActionLength C (y n) /
      (C.layout (y n)).1) atTop (𝓝 ratio) := by
    simpa only [y, Function.comp_apply] using! hr₁.comp hγ.tendsto_atTop
  have hd₂ : Tendsto (fun n => (C.layout (y n)).2.2.1) atTop (𝓝 δ₀) := by
    simpa only [y, Function.comp_apply] using! hδ.comp hγ.tendsto_atTop
  have hc₂ : Tendsto (fun n => endpointSlow C (y n)) atTop (𝓝 χ₀) := by
    simpa only [y, Function.comp_apply] using! hχ.comp hγ.tendsto_atTop
  have hη₂ : Tendsto (fun n => (C.layout (y n)).2.2.2.2.2.2.2) atTop (𝓝 η₀) := by
    simpa only [y, Function.comp_apply] using! hη.comp hγ.tendsto_atTop
  obtain ⟨R⟩ := segmentFieldRoom_exists S reference χ₀ η₀ δ₀ ratio
    href hχ₀ hη₀ hδ₀ hratio₀
  obtain ⟨Q, hQ⟩ := segmentKernel_with_forwardPlanSources R
  let ε := min Q.room.amp Q.room.inRad / 2
  have hε : 0 < ε := half_pos (lt_min Q.room.amp_pos Q.room.inRad_pos)
  have hεA : ε < Q.room.amp := by
    have hmin := min_le_left Q.room.amp Q.room.inRad
    dsimp only [ε]
    linarith [Q.room.amp_pos]
  have hεI : ε < Q.room.inRad := by
    have hmin := min_le_right Q.room.amp Q.room.inRad
    dsimp only [ε]
    linarith [Q.room.inRad_pos]
  have hεA₂ : ε ≤ Q.room.amp / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεI₂ : ε ≤ Q.room.inRad / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨T, hT, hm⟩ := hmiddle ε hε
  have hpconv := middleParameters_tendsto C y hy hq₂ hd₂ hδ₀ hr₂ hratio₀ hc₂ hη₂ T hT.le
  have hproom : ∀ᶠ n in atTop,
      ‖middleParameters C (y n) T - normalCenter S χ₀ η₀ δ₀ ratio‖ < Q.room.pSlack := by
    simpa only [dist_eq_norm] using
      Metric.tendsto_nhds.mp hpconv Q.room.pSlack Q.room.pSlack_pos
  have hS : Tendsto (fun n => additiveBActionLength C (y n)) atTop atTop := by
    simpa only [Nat.cast_one, div_one] using
      additiveB_action_fraction_tendsto C y hy hq₂ 1 (by decide)
  have hrate : Tendsto (fun n => additiveBActionLength C (y n) - 2 * T) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hS.eventually_ge_atTop (b + 2 * T)] with n hn
    linarith only [hn]
  refine ⟨fun n => τ (γ n), hτ.comp hγ, reference, χ₀, η₀, δ₀, R, Q, T, hQ, hT, hrate, hpconv, ?_⟩
  filter_upwards [hm, hproom, hrate.eventually_gt_atTop Q.room.thr] with n hn hpn hrn
  change 2 * T < additiveBActionLength C (y n) ∧ _ at hn
  have hstart := hn.2 T (show T ∈ Icc T (additiveBActionLength C (y n) - T) from
    ⟨le_rfl, by linarith only [hn.1]⟩)
  have hend := hn.2 (additiveBActionLength C (y n) - T)
    (show additiveBActionLength C (y n) - T ∈ Icc T (additiveBActionLength C (y n) - T) from
      ⟨by linarith only [hn.1], le_rfl⟩)
  have had : segmentPoint C (y n) reference T
      (additiveBActionLength C (y n) - 2 * T) ∈ Q.room.domain := by
    apply (middle_point_mem_iff C Q (y n) T).mpr
    exact ⟨hrn, hstart.2.1.trans hεA, hend.2.2.trans hεA, hstart.1.trans hεI, hpn⟩
  have hs : ∀ t ∈ Icc (0 : ℝ) 1,
      |additiveBActionState C (y n)
        (T + (additiveBActionLength C (y n) - 2 * T) * t) - reference| < R.spec.base.stateBound := by
    intro t ht
    have hu : T + (additiveBActionLength C (y n) - 2 * T) * t ∈
        Icc T (additiveBActionLength C (y n) - T) := by
      have hh : 0 ≤ additiveBActionLength C (y n) - 2 * T := by linarith only [hn.1]
      constructor
      · linarith only [mul_nonneg hh ht.1]
      · linarith only [mul_le_of_le_one_right hh ht.2]
    exact (hn.2 _ hu).1.trans (hεI.trans Q.room.inRad_lt_bound)
  refine ⟨hn.1, had, hs, ?_, ?_⟩
  · intro u hu
    have h := hn.2 u hu
    exact ⟨h.1.trans_le hεI₂, h.2.1.trans_le hεA₂, h.2.2.trans_le hεA₂⟩
  have heq := original_segment_transfer C R (hy n) Q hT.le
    (show 0 ≤ additiveBActionLength C (y n) - 2 * T by linarith only [hn.1])
    (show T + (additiveBActionLength C (y n) - 2 * T) ≤ additiveBActionLength C (y n) by
      linarith only [hT]) had hs
  have hsum : T + (additiveBActionLength C (y n) - 2 * T) = additiveBActionLength C (y n) - T := by ring
  simpa only [LayerRoom.kernel_transfer, hsum, y] using! heq

theorem middle_kernel_concrete_admission {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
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
    middle_kernel_forward_admission C workingRoom x hx hq ratio hratio
  exact ⟨σ, hσ, reference, χ, η, δ, R, Q, T, hQ.concretePlans, hrest⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
