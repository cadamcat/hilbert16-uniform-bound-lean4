import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActionLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBProfileFractions
/-! # Signed middle controls have a cut-independent limit

The original endpoint amplitudes remain the reference controls. Removing
any fixed action strips multiplies them by signed powers tending to one.
Source: 10-terminal.tex:530–555,973–1029; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
  (C : AdditiveBCertificate K S)

def middleSlow (x : Space a) (T : ℝ) : Space S.slow.count :=
  let (q, Q, _, χ, _, _, _, _) := C.layout x
  fun i => if S.slow.exponent i < 0 then
    slowProfiles S.slow q Q (additiveBActionPoint C x T) χ i
  else slowProfiles S.slow q Q
    (additiveBActionPoint C x (additiveBActionLength C x - T)) χ i

/-- The full signed local slow amplitudes factor through the original
physical endpoints, with no absolute-value replacement of the powers. -/
theorem middleSlow_factor {x : Space a} (hx : x ∈ K.domain)
    {T : ℝ} (hT : 0 ≤ T) (hTS : 2 * T ≤ additiveBActionLength C x) :
    middleSlow C x T = fun i => endpointSlow C x i *
      if S.slow.exponent i < 0 then
        (additiveBActionPoint C x T / (C.layout x).1) ^ (S.slow.exponent i : ℝ)
      else (additiveBActionPoint C x (additiveBActionLength C x - T) /
        additiveBActionPoint C x (additiveBActionLength C x)) ^ (S.slow.exponent i : ℝ) := by
  have hq := (additiveB_admitted_action_ratio C hx).1
  have hQ : 0 < (C.layout x).2.1 := by
    have had := (C.admitted x).mp hx
    have hQq : 4 * (C.layout x).1 < (C.layout x).2.1 := had.2.1
    linarith only [hq, hQq]
  have hw₀ := action_point_positive C hx (show (0 : ℝ) ≤ 0 by rfl)
  have hw₁ := action_point_positive C hx (action_length_positive C hx).le
  have hwT := action_point_positive C hx hT
  have hwR := action_point_positive C hx (show 0 ≤ additiveBActionLength C x - T by linarith)
  have hl := additiveB_slow_profile_reanchor S.slow (C.layout x).1 (C.layout x).2.1
    (additiveBActionPoint C x 0) (additiveBActionPoint C x (additiveBActionLength C x))
    (additiveBActionPoint C x T) (C.layout x).2.2.2.1 hq hQ hw₀ hw₁ hwT
  have hr := additiveB_slow_profile_reanchor S.slow (C.layout x).1 (C.layout x).2.1
    (additiveBActionPoint C x 0) (additiveBActionPoint C x (additiveBActionLength C x))
    (additiveBActionPoint C x (additiveBActionLength C x - T))
    (C.layout x).2.2.2.1 hq hQ hw₀ hw₁ hwR
  change slowProfiles S.slow _ _ _ _ =
    slowProfiles S.slow _ _ _ (endpointSlow C x) at hl hr
  funext i
  simp only [middleSlow]
  split_ifs with hi
  · rw [congrFun hl i]
    simp only [slowProfiles, hi, ite_true, action_point_zero C hx, Real.rpow_eq_pow]
  · rw [congrFun hr i]
    simp only [slowProfiles, hi, ite_false, Real.rpow_eq_pow]

/-- The same limiting endpoint amplitudes work for every fixed cut. -/
theorem middleSlow_tendsto (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    {δ₀ ratio : ℝ} {χ₀ : Space S.slow.count}
    (hδ : Tendsto (fun n => (C.layout (x n)).2.2.1) atTop (𝓝 δ₀))
    (hδ₀ : |δ₀| < 1 / 4)
    (hratio : Tendsto (fun n => additiveBActionLength C (x n) /
      (C.layout (x n)).1) atTop (𝓝 ratio)) (hratio₀ : 0 ≤ ratio)
    (hχ : Tendsto (fun n => endpointSlow C (x n)) atTop (𝓝 χ₀))
    (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => middleSlow C (x n) T) atTop (𝓝 χ₀) := by
  have hS : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop := by
    simpa only [Nat.cast_one, div_one] using
      additiveB_action_fraction_tendsto C x hx hq 1 (by decide)
  have hlarge := hS.eventually_ge_atTop (2 * T)
  have hleft := cut_point_ratio_tendsto C x hx hq hδ hδ₀ T
  have hright := trimmed_point_ratio_tendsto C x hx hq hδ hδ₀ hratio hratio₀ T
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

/-- Packing the independent ordinary copies preserves their joint limit. -/
theorem normalCenter_tendsto {χ : ℕ → Space S.slow.count}
    {η : ℕ → Space S.ordinaryDimension} {δ μ : ℕ → ℝ}
    {χ₀ : Space S.slow.count} {η₀ : Space S.ordinaryDimension} {δ₀ μ₀ : ℝ}
    (hχ : Tendsto χ atTop (𝓝 χ₀)) (hη : Tendsto η atTop (𝓝 η₀))
    (hδ : Tendsto δ atTop (𝓝 δ₀)) (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    Tendsto (fun n => normalCenter S (χ n) (η n) (δ n) (μ n)) atTop
      (𝓝 (normalCenter S χ₀ η₀ δ₀ μ₀)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [normalCenter, Fin.append_left] using (tendsto_pi_nhds.mp hχ) i
    · simpa only [normalCenter, Fin.append_left, Fin.append_right] using (tendsto_pi_nhds.mp hη) i
  · fin_cases i
    · simpa [normalCenter] using hδ
    · simpa [normalCenter] using hμ

end Hilbert16.RawPackets.AdditiveBActionNormalization
