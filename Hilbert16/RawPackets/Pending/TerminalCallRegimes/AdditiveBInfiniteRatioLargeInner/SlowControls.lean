import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActionLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SlowLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.PhysicalCuts
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Cut-independent controls at an infinite additive clock ratio

The original working room selects the signed endpoint profiles and ordinary
controls before any fixed action strips are removed. Their limits persist
at the trimmed physical endpoints, whose action ratio remains divergent.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
  (C : AdditiveBCertificate K S)

/-- Every fixed cut retains the same signed endpoint profile limit when
the inner clock diverges. The total action ratio need not have a finite limit.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–767. -/
theorem middleSlow_tendsto_of_inner_large (x : ℕ → Space a)
    (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    {δ₀ : ℝ} {χ₀ : Space S.slow.count}
    (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ₀))
    (hδ₀ : |δ₀| < 1 / 4)
    (hχ : Tendsto (fun n => endpointSlow C (x n)) atTop (𝓝 χ₀))
    (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => middleSlow C (x n) T) atTop (𝓝 χ₀) := by
  have hS : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop := by
    simpa only [Nat.cast_one, div_one] using
      additiveB_action_fraction_tendsto C x hx hq 1 (by decide)
  have hlarge := hS.eventually_ge_atTop (2 * T)
  have hleft := cut_point_ratio_tendsto C x hx hq hδ hδ₀ T
  have hright := additiveB_trimmed_endpoint_ratio_tendsto C x hx hq T hT
  apply tendsto_pi_nhds.mpr
  intro i
  have hχi := (tendsto_pi_nhds.mp hχ) i
  have hpL := hleft.rpow_const (p := (S.slow.exponent i : ℝ)) (Or.inl one_ne_zero)
  have hpR := hright.rpow_const (p := (S.slow.exponent i : ℝ)) (Or.inl one_ne_zero)
  have hlim : Tendsto (fun n => endpointSlow C (x n) i *
      if S.slow.exponent i < 0 then
        (additiveBActionPoint C (x n) T / (C.layout (x n)).1) ^ (S.slow.exponent i : ℝ)
      else (additiveBActionPoint C (x n) (additiveBActionLength C (x n) - T) /
        additiveBActionPoint C (x n) (additiveBActionLength C (x n))) ^ (S.slow.exponent i : ℝ))
      atTop (𝓝 (χ₀ i)) := by
    split_ifs
    · simpa only [Real.one_rpow, mul_one] using hχi.mul hpL
    · simpa only [Real.one_rpow, mul_one] using hχi.mul hpR
  apply hlim.congr'
  filter_upwards [hlarge] with n hn
  exact (congrFun (middleSlow_factor C (hx n) hT hn) i).symm

/-- A fixed strip preserves both large clocks of the residual additive
middle: its initial physical clock and its action-to-initial-clock ratio.
The logarithmic correction retains its selected finite limit.
Source: 10-terminal.tex:517–533,973–1029; 11-counting.tex:724–750. -/
theorem middle_scalar_controls_infinite_ratio (x : ℕ → Space a)
    (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    {δ₀ : ℝ}
    (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ₀))
    (hδ₀ : |δ₀| < 1 / 4)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => (C.layout (x n)).2.2.1 /
      (additiveBActionPoint C (x n) T / (C.layout (x n)).1)) atTop (𝓝 δ₀) ∧
    Tendsto (fun n => additiveBActionPoint C (x n) T) atTop atTop ∧
    Tendsto (fun n => (additiveBActionLength C (x n) - 2 * T) /
      additiveBActionPoint C (x n) T) atTop atTop := by
  have hy := cut_point_ratio_tendsto C x hx hq hδ hδ₀ T
  refine ⟨by simpa only [div_one] using! hδ.div hy one_ne_zero, ?_, ?_⟩
  · apply tendsto_atTop_mono (fun n => ?_) hq
    have hp := additiveB_admitted_action_ratio C (hx n)
    exact (additiveB_action_point_spec _ _ _ hp.1 hp.2.1 hT).1
  · have hcut := fixed_cut_div_inner_tendsto C x hq (2 * T)
    have hnum : Tendsto (fun n => (additiveBActionLength C (x n) - 2 * T) /
        (C.layout (x n)).1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [hratio.eventually_ge_atTop (b + 2),
        hcut.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hn hc
      have hp := additiveB_admitted_action_ratio C (hx n)
      have heq : (additiveBActionLength C (x n) - 2 * T) / (C.layout (x n)).1 =
          (C.layout (x n)).2.1 / (C.layout (x n)).1 - 1 -
            2 * T / (C.layout (x n)).1 := by
        simp only [additiveBActionLength, sub_div, div_self hp.1.ne']
      rw [heq]
      linarith only [hn, hc]
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hinv : Tendsto (fun n => 1 /
        (additiveBActionPoint C (x n) T / (C.layout (x n)).1)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [div_one] using! hone.div hy one_ne_zero
    have hlim : Tendsto (fun n => ((additiveBActionLength C (x n) - 2 * T) /
        (C.layout (x n)).1) /
          (additiveBActionPoint C (x n) T / (C.layout (x n)).1)) atTop atTop := by
      simpa only [one_div, ← div_eq_mul_inv] using hnum.atTop_mul_pos zero_lt_one hinv
    apply hlim.congr'
    exact Eventually.of_forall fun n =>
      div_div_div_cancel_right₀ (additiveB_admitted_action_ratio C (hx n)).1.ne' _ _

/-- The original working room selects one subsequence and strict ordinary
limits before every later fixed action cut. Signed profile limits and both
large middle clocks are retained on this same subsequence.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:724–778. -/
theorem selected_infinite_ratio_middle_controls
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (δ : ℝ) (χ : Space S.slow.count) (η : Space S.ordinaryDimension),
        |δ| < 1 / 4 ∧ ‖χ‖ < S.profileRadius ∧
        ‖η - S.parameterCenter‖ < S.parameterRadius ∧
        Tendsto (fun n => (C.layout (x (σ n))).2.2.1) atTop (𝓝 δ) ∧
        Tendsto (fun n => endpointSlow C (x (σ n))) atTop (𝓝 χ) ∧
        Tendsto (fun n => (C.layout (x (σ n))).2.2.2.2.2.2.2) atTop (𝓝 η) ∧
        ∀ T : ℝ, 0 ≤ T →
          Tendsto (fun n => middleSlow C (x (σ n)) T) atTop (𝓝 χ) ∧
          Tendsto (fun n => (C.layout (x (σ n))).2.2.1 /
            (additiveBActionPoint C (x (σ n)) T / (C.layout (x (σ n))).1)) atTop (𝓝 δ) ∧
          Tendsto (fun n => additiveBActionPoint C (x (σ n)) T) atTop atTop ∧
          Tendsto (fun n => (additiveBActionLength C (x (σ n)) - 2 * T) /
            additiveBActionPoint C (x (σ n)) T) atTop atTop := by
  obtain ⟨σ, hσ, δ, χ, η, hδ₀, hχ₀, hη₀, hδ, hχ, hη⟩ :=
    endpoint_controls_subsequence C ((additiveB_workingRoom_iff_source C).mp workingRoom) x hx
  have hqσ := hq.comp hσ.tendsto_atTop
  have hratioσ := hratio.comp hσ.tendsto_atTop
  refine ⟨σ, hσ, δ, χ, η, hδ₀, hχ₀, hη₀, hδ, hχ, hη, ?_⟩
  intro T hT
  exact ⟨middleSlow_tendsto_of_inner_large C (fun n => x (σ n)) (fun n => hx _) hqσ
      hδ hδ₀ hχ T hT,
    middle_scalar_controls_infinite_ratio C (fun n => x (σ n)) (fun n => hx _) hqσ
      hδ hδ₀ hratioσ T hT⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
