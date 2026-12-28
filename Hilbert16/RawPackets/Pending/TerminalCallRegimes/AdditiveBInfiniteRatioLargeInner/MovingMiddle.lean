import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Limits at moving original action points

A point whose two action distances diverge eventually belongs to every
fixed trimmed middle interval. The same selected reference therefore
controls moving cuts without any further extraction.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The original uniform middle estimate supplies state and full fast-profile
limits at every moving cut with two divergent endpoint distances.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778. -/
theorem moving_middle_tendsto {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (x : ℕ → Space a) (w : ℝ)
    (hreference : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ᶠ n in atTop, 2 * T < additiveBActionLength C (x n) ∧
        ∀ u ∈ Icc T (additiveBActionLength C (x n) - T),
          let (q, Q, δ, _, e, d, _, _) := C.layout (x n)
          let v := additiveBActionPoint C (x n) u
          |additiveBActionState C (x n) u - w| < ε ∧
            ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ < ε ∧
            ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ < ε)
    (u : ℕ → ℝ) (hu : Tendsto u atTop atTop)
    (hv : Tendsto (fun n => additiveBActionLength C (x n) - u n) atTop atTop) :
    Tendsto (fun n => additiveBActionState C (x n) (u n)) atTop (𝓝 w) ∧
      Tendsto (fun n =>
        let (q, _, δ, _, e, _, _, _) := C.layout (x n)
        additiveLeftProfiles S.left S.leftPower q δ (additiveBActionPoint C (x n) (u n)) e)
        atTop (𝓝 0) ∧
      Tendsto (fun n =>
        let (q, Q, δ, _, _, d, _, _) := C.layout (x n)
        additiveRightProfiles S.right S.rightPower q Q δ (additiveBActionPoint C (x n) (u n)) d)
        atTop (𝓝 0) := by
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      let (q, Q, δ, _, e, d, _, _) := C.layout (x n)
      let v := additiveBActionPoint C (x n) (u n)
      |additiveBActionState C (x n) (u n) - w| < ε ∧
        ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ < ε ∧
        ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ < ε := by
    obtain ⟨T, -, hT⟩ := hreference ε hε
    filter_upwards [hT, hu.eventually_ge_atTop T, hv.eventually_ge_atTop T]
      with n hn hnu hnv
    exact hn.2 (u n) ⟨hnu, by linarith only [hnv]⟩
  refine ⟨Metric.tendsto_nhds.mpr ?_, Metric.tendsto_nhds.mpr ?_,
    Metric.tendsto_nhds.mpr ?_⟩
  · intro ε hε
    filter_upwards [hsmall ε hε] with n hn
    rcases hl : C.layout (x n) with ⟨q, Q, δ, χ, e, d, z, η⟩
    simp only [hl] at hn
    simpa only [Real.dist_eq] using hn.1
  · intro ε hε
    filter_upwards [hsmall ε hε] with n hn
    rcases hl : C.layout (x n) with ⟨q, Q, δ, χ, e, d, z, η⟩
    simp only [hl] at hn ⊢
    simpa only [dist_zero_right] using hn.2.1
  · intro ε hε
    filter_upwards [hsmall ε hε] with n hn
    rcases hl : C.layout (x n) with ⟨q, Q, δ, χ, e, d, z, η⟩
    simp only [hl] at hn ⊢
    simpa only [dist_zero_right] using hn.2.2

end Hilbert16.RawPackets.AdditiveBActionNormalization
