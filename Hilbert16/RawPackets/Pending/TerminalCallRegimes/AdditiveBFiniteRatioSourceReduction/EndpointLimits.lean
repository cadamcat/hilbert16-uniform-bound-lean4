import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActionLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControlBounds
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalTube
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SlowLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Limits of actual fixed endpoint strips

The original closed profile and state boxes select full independent
endpoint arguments. Their local action ratio tends to zero.
Source: 10-terminal.tex:530–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
  (C : AdditiveBCertificate K S)

theorem strip_ratio_tendsto (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => T / additiveBActionPoint C (x n) (s n)) atTop (𝓝 (0 : ℝ)) := by
  apply squeeze_zero (fun n => div_nonneg hT (action_point_positive C (hx n) (hs n)).le)
    (fun n => ?_) (fixed_cut_div_inner_tendsto C x hq T)
  have hm := additiveB_admitted_action_ratio C (hx n)
  exact div_le_div_of_nonneg_left hT hm.1
    (additiveB_action_point_spec _ _ _ hm.1 hm.2.1 (hs n)).1

/-- Full endpoint arguments select a limit with the whole larger original
state tube in its analytic source domain. The strip may move with the old
arguments, including the terminal strip starting at the old length minus
a fixed cut. -/
theorem endpoint_strip_subsequence
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (T : ℝ) (hT : 0 ≤ T)
    (hfit : ∀ n, s n + T ≤ additiveBActionLength C (x n)) :
    ∃ (σ : ℕ → ℕ) (p : Space (segmentCount S)) (r : ℝ),
      StrictMono σ ∧ 0 < r ∧ r < S.stateRadius ∧
      Tendsto (fun n => segmentPoint C (x (σ n)) 0 (s (σ n)) T) atTop (𝓝 p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z - S.stateCenter| < S.stateRadius →
        (p, t, z) ∈ endpointDomain S) ∧
      ∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
        |additiveBActionState C (x (σ n)) (s (σ n) + T * t) - S.stateCenter| ≤ r := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := working_action_room C workingRoom
  let f := fun n =>
    let y := segmentLayout C (x n) 0 (s n) T
    (y.2.1, y.2.2.1, y.2.2.2.1, stripSlow C (x n) (s n) T,
      (C.layout (x n)).2.2.2.2.2.2.2, stripDelta C (x n) (s n))
  let A := Metric.closedBall (0 : Space S.left.count) ρ ×ˢ
    (Metric.closedBall (0 : Space S.right.count) ρ ×ˢ
      (Icc (S.stateCenter - r) (S.stateCenter + r) ×ˢ
        (Metric.closedBall (0 : Space S.slow.count) ρ ×ˢ
          (Metric.closedBall S.parameterCenter C.parameterSlack ×ˢ
            Icc (-C.amplitude) C.amplitude))))
  have hA : IsCompact A := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc))))
  have hf : ∀ n, f n ∈ A := by
    intro n
    have hstart : s n ∈ Icc (0 : ℝ) (additiveBActionLength C (x n)) :=
      ⟨hs n, by linarith only [hfit n, hT]⟩
    have hend : s n + T ∈ Icc (0 : ℝ) (additiveBActionLength C (x n)) :=
      ⟨add_nonneg (hs n) hT, hfit n⟩
    have hb₀ := hb (x n) (hx n) (s n) hstart
    have hb₁ := hb (x n) (hx n) (s n + T) hend
    have hv := abs_le.mp hb₀.2.2.2
    have hχ := stripSlow_bound C hρ.le hb₀.1 hb₁.1
    have hη : ‖(C.layout (x n)).2.2.2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack :=
      ((C.admitted _).mp (hx n)).2.2.2.2.2.2.2.le
    have hδ := abs_le.mp (stripDelta_bound C (hx n) (hs n))
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, hδ⟩
    · simp only [f, segmentLayout, Metric.mem_closedBall, dist_zero_right]
      exact hb₀.2.1
    · simp only [f, segmentLayout, Metric.mem_closedBall, dist_zero_right]
      exact hb₁.2.2.1
    · dsimp only [f, segmentLayout]
      constructor <;> linarith only [hv.1, hv.2]
    · simpa only [f, Metric.mem_closedBall, dist_zero_right] using hχ
    · simpa only [f, Metric.mem_closedBall, dist_eq_norm] using hη
  obtain ⟨b, hbA, σ, hσ, hconv⟩ := hA.tendsto_subseq hf
  let E := b.1
  let H := b.2.1
  let v := b.2.2.1
  let χ := b.2.2.2.1
  let η := b.2.2.2.2.1
  let δ := b.2.2.2.2.2
  let p := (layerEquiv S.left.count S.right.count (parameterCount S)).symm
    (T, E, H, v, normalCenter S χ η δ 0)
  have hE : ‖E‖ ≤ ρ := by
    simpa only [E, Metric.mem_closedBall, dist_zero_right] using hbA.1
  have hH : ‖H‖ ≤ ρ := by
    simpa only [H, Metric.mem_closedBall, dist_zero_right] using hbA.2.1
  have hχ : ‖χ‖ ≤ ρ := by
    simpa only [χ, Metric.mem_closedBall, dist_zero_right] using hbA.2.2.2.1
  have hη : ‖η - S.parameterCenter‖ ≤ C.parameterSlack := by
    simpa only [η, Metric.mem_closedBall, dist_eq_norm] using hbA.2.2.2.2.1
  have hδ : |δ| ≤ C.amplitude := abs_le.mpr hbA.2.2.2.2.2
  have hm := (strip_ratio_tendsto C x hx hq s hs T hT).comp hσ.tendsto_atTop
  have hα := normalCenter_tendsto hconv.snd_nhds.snd_nhds.snd_nhds.fst_nhds
    hconv.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds
    hconv.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds hm
  have htuple : Tendsto (fun n => (T, (f (σ n)).1, (f (σ n)).2.1,
      (f (σ n)).2.2.1, normalCenter S (f (σ n)).2.2.2.1
        (f (σ n)).2.2.2.2.1 (f (σ n)).2.2.2.2.2
        (T / additiveBActionPoint C (x (σ n)) (s (σ n))))) atTop
      (𝓝 (T, E, H, v, normalCenter S χ η δ 0)) :=
    tendsto_const_nhds.prodMk_nhds (hconv.fst_nhds.prodMk_nhds
    (hconv.snd_nhds.fst_nhds.prodMk_nhds (hconv.snd_nhds.snd_nhds.fst_nhds.prodMk_nhds hα)))
  refine ⟨σ, p, r, hσ, hr, hrS, ?_, ?_, ?_⟩
  · have hp := ((layerEquiv S.left.count S.right.count (parameterCount S)).symm.continuous.tendsto
      (T, E, H, v, normalCenter S χ η δ 0)).comp htuple
    simp only [p, f, E, H, v, χ, η, δ, segmentPoint, segmentLayout,
      stripSlow, stripDelta, Function.comp_apply] at hp ⊢
    exact hp
  · intro t ht z hz
    exact endpoint_baseline_room S T v δ t z E H χ η hT
      (hδ.trans_lt (C.amplitude_small.trans_le (min_le_right _ _))) ht
      (hχ.trans_lt hρS) (hE.trans_lt hρS) (hH.trans_lt hρS) hz
      (hη.trans_lt C.parameterSlack_small)
  · intro n t ht
    apply (hb (x (σ n)) (hx _) (s (σ n) + T * t) _).2.2.2
    exact ⟨add_nonneg (hs _) (mul_nonneg hT ht.1),
      by linarith only [hfit (σ n), mul_le_of_le_one_right hT ht.2]⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
