import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ProfileGeometry
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Clock geometry of a fixed original action fraction

For bounded old inner clocks, a fixed fraction has a positive limiting
ratio to the old outer clock and leaves a growing omitted action tail.
Source: 10-terminal.tex:517–555; 11-counting.tex:734–750.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint

/-- A single lower bound on the old action length supplies the central
clock chamber, both signed-power ratio bounds, and the omitted-tail bound. -/
theorem central_fraction_geometry {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) {x : Space a} (hx : x ∈ K.domain)
    (M T : ℝ) (k : ℕ) (hqM : (C.layout x).1 ≤ M) (hT : 0 < T) (hk : 2 ≤ k)
    (hL : 10 * (k : ℝ) * (M + T + 1) ≤ additiveBActionLength C x) :
    let L := additiveBActionLength C x
    let v := additiveBActionPoint C x T
    let R := v + (L / (k : ℝ) - T)
    T ≤ L / (k : ℝ) ∧ L / (k : ℝ) ≤ L - T ∧ 4 * v < R ∧
      0 < R / (C.layout x).2.1 ∧ R / (C.layout x).2.1 ≤ 2 / (k : ℝ) ∧
      (R / (C.layout x).2.1)⁻¹ ≤ 3 * (k : ℝ) ∧
      L / 2 ≤ L - L / (k : ℝ) := by
  let q := (C.layout x).1
  let Q := (C.layout x).2.1
  let L := additiveBActionLength C x
  let v := additiveBActionPoint C x T
  let R := v + (L / (k : ℝ) - T)
  change T ≤ L / (k : ℝ) ∧ L / (k : ℝ) ≤ L - T ∧ 4 * v < R ∧
    0 < R / Q ∧ R / Q ≤ 2 / (k : ℝ) ∧ (R / Q)⁻¹ ≤ 3 * (k : ℝ) ∧
    L / 2 ≤ L - L / (k : ℝ)
  have hq : 0 < q := (additiveB_admitted_action_ratio C hx).1
  have hM : 0 < M := hq.trans_le hqM
  have hk₂ : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkp : 0 < (k : ℝ) := by linarith only [hk₂]
  have hLp : 0 < L := action_length_positive C hx
  have hQeq : Q = L + q := by dsimp only [Q, L, q, additiveBActionLength]; ring
  have hQ : 0 < Q := by rw [hQeq]; positivity
  have hpoint := original_action_point_bounds C hx hT.le
  change q + (4 / 5 : ℝ) * T ≤ v ∧ v ≤ q + (4 / 3 : ℝ) * T at hpoint
  have hv : 0 < v := hq.trans_le (by linarith only [hpoint.1, hT])
  have hU : 10 * (M + T + 1) ≤ L / (k : ℝ) := by
    apply (le_div_iff₀ hkp).mpr
    nlinarith only [hL]
  have hUT : T ≤ L / (k : ℝ) := by linarith only [hU, hM, hT]
  have hhalf : L / (k : ℝ) ≤ L / 2 :=
    div_le_div_of_nonneg_left hLp.le (by norm_num) hk₂
  have hfit : L / (k : ℝ) ≤ L - T := by linarith only [hhalf, hUT]
  have hfour : 4 * v < R := by dsimp only [R]; linarith only [hU, hpoint.2, hqM, hM, hT]
  have hR : 0 < R := (by linarith only [hv] : 0 < 4 * v).trans hfour
  have hkR : (k : ℝ) * R = L + (k : ℝ) * (v - T) := by
    dsimp only [R]
    field_simp
    <;> ring
  have hsmall : (k : ℝ) * (M + T + 1) ≤ L / 10 := by linarith only [hL]
  have hupper : (k : ℝ) * R ≤ 2 * Q := by
    rw [hkR, hQeq]
    nlinarith only [hsmall, hpoint.2, hqM, hM, hT, hkp, hq, hLp]
  have hlower : Q ≤ 3 * (k : ℝ) * R := by
    rw [show 3 * (k : ℝ) * R = 3 * ((k : ℝ) * R) by ring, hkR, hQeq]
    have hMsmall : M ≤ (k : ℝ) * (M + T + 1) := by
      nlinarith only [hk₂, hM, hT]
    nlinarith only [hsmall, hpoint.1, hq, hkp, hMsmall, hqM]
  refine ⟨hUT, hfit, hfour, div_pos hR hQ, ?_, ?_, ?_⟩
  · apply (div_le_div_iff₀ hQ hkp).mpr
    nlinarith only [hupper]
  · rw [inv_div]
    exact (div_le_iff₀ hR).mpr hlower
  · linarith only [hhalf]

end Hilbert16.RawPackets.AdditiveBActionNormalization
