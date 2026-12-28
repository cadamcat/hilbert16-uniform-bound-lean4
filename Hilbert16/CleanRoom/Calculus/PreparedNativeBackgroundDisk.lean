import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedNativeAnalyticStrip
/-! # The common background bound on native logarithmic disks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- One compact native chart range bounds the actual background at
every selected complex argument. Source: `02-flags.tex:352–364,735–774`;
`04-calculus.tex:695–709,751–812`. -/
theorem FlagChartExtension.background_bound_on_compact (E : FlagChartExtension C)
    {K : Set (ComplexSpace n)} (compact : IsCompact K) (fit : K ⊆ E.domain) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ K, ∀ j, ‖E.background z j‖ ≤ M := by
  have estimates (j : Fin m) :=
    compact.exists_bound_of_continuousOn ((E.background_analytic j).continuousOn.mono fit)
  choose bound pays using estimates
  let M := 1 + ∑ j, |bound j|
  refine ⟨M, by dsimp only [M]; positivity, fun z hit j => ?_⟩
  have term : |bound j| ≤ ∑ l, |bound l| :=
    Finset.single_le_sum (fun l _ => abs_nonneg (bound l)) (Finset.mem_univ j)
  exact (pays j z hit).trans ((le_abs_self _).trans (by dsimp only [M]; linarith only [term]))

/-- The order-zero Taylor comparison identifies the same background
and reference at their real point. Source: `02-flags.tex:352–364`. -/
theorem ControlledBackground.value_eq_reference_on_real {N : ℕ} (B : ControlledBackground N)
    (u : ℝ) (hit : (u : ℂ) ∈ B.domain) : B.value u = B.reference u := by
  have taylor : realTaylor N B.reference u 0 = B.reference u := by
    rw [realTaylor, Finset.sum_eq_single 0]
    · simp [realJet]
    · intro j _ hj
      simp [zero_pow hj]
    · simp
  have comparison := B.comparison 0 (Nat.zero_le N) u 0 (by simpa using hit)
  have bound : ‖B.value u - B.reference u‖ ≤ 0 := by
    simpa [realJet, taylor, pow_succ] using comparison
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))

/-- The retained background controls read the exact native real
background as a real germ. Source: `02-flags.tex:352–364`;
`04-calculus.tex:751–812`. -/
theorem BandDetermination.nativeStrip_realBackground {P : FreePath F} (D : BandDetermination P)
    {N : ℕ} (B : Fin m → ControlledBackground N) {width : ℝ} (widthPositive : 0 < width)
    (control : ∀ i, (B i).domain = {z | |z.im| < width / 2} ∧
      (B i).value = (fun z => D.background z i) ∧
      (B i).reference = (fun t => (P.referenceBackground t i : ℂ))) :
    ∀ u : ℝ, ∀ᶠ t : ℝ in 𝓝 u, ∀ i, D.background t i = (P.referenceBackground t i : ℂ) := by
  intro u
  filter_upwards with t i
  have point : (t : ℂ) ∈ (B i).domain := by
    rw [(control i).1]
    change |(t : ℂ).im| < width / 2
    simpa only [Complex.ofReal_im, abs_zero] using half_pos widthPositive
  have same := ControlledBackground.value_eq_reference_on_real (B i) t point
  rw [(control i).2.1, (control i).2.2] at same
  exact same

/-- All the logarithmic disks with this common numerical floor fit
inside the native interpolation strip. This keeps the original fixed
ordinary width throughout the estimate. Source:
`02-flags.tex:352–364,508–529`; `04-calculus.tex:705–711,747–753`. -/
theorem preparedLogDisk_subset_nativeStrip {width f u : ℝ} (widthPositive : 0 < width)
    (floor : 2 / width ≤ 1 + Real.log f) (one : 1 ≤ f) {power : ℕ} (order : 1 ≤ power) :
    closedBall (u : ℂ) (1 / (1 + Real.log f) ^ power) ⊆ interpolationStrip width := by
  let L := 1 + Real.log f
  have Lone : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg one]
  have pay : 2 / width ≤ L ^ power := floor.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ Lone order))
  have radius : 1 / L ^ power ≤ width / 2 := by
    have nonnegative := (div_le_iff₀ widthPositive).mp pay
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le Lone) _)).mpr
    linarith only [nonnegative]
  intro z hit
  have distance := mem_closedBall.mp hit
  rw [dist_eq_norm] at distance
  have imag := (Complex.abs_im_le_norm (z - (u : ℂ))).trans (distance.trans radius)
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at imag
  exact imag.trans_lt (by linarith only [widthPositive])

#print axioms FlagChartExtension.background_bound_on_compact
#print axioms ControlledBackground.value_eq_reference_on_real
#print axioms BandDetermination.nativeStrip_realBackground
#print axioms preparedLogDisk_subset_nativeStrip

end Hilbert16.CleanRoom
