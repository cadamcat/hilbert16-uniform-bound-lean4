import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.InterpolantSlowWith
import Hilbert16.CleanRoom.Calculus.InterpolantStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.InterpolationScheme
/-! # Strip tests through given real points

Any family of real ordinary values near the ordinary point is read by strip tests at any given times.
The tests start a fixed step before their times, stay in one compact box, and their positive jets are
small everywhere, uniformly in the member, for the bumps are broad at late times.
Source: `04-calculus.tex:46–57,695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {r : ℕ}

/-- Two concentric balls about the ordinary point. Source: `04-calculus.tex:46–50`. -/
def concentricRoom (c : Space r) {ρ : ℝ} (positive : 0 < ρ) : OrdinaryRoom r c where
  smaller := ball (Blueprint.complexify c) ρ
  larger := ball (Blueprint.complexify c) (2 * ρ)
  smaller_open := isOpen_ball
  larger_open := isOpen_ball
  smaller_convex := convex_ball _ _
  larger_convex := convex_ball _ _
  contains_germ := mem_ball_self positive
  compact_closure := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  larger_compact_closure :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  closure_inside := closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  slack := ρ
  slack_positive := positive
  slack_ball x hx y hy := by
    have first := mem_closedBall.mp (closure_ball_subset_closedBall hx)
    have second := mem_ball.mp hy
    rw [mem_ball]
    linarith [dist_triangle y x (Blueprint.complexify c)]

/-- Strip tests started at other times: their tests fill the whole strip, so every start serves. -/
def StripTests.withStart {r : ℕ} {c : Space r} {ι : Type} (O : StripTests r c ι) (start : ι → ℝ) :
    StripTests r c ι where
  width := O.width
  width_positive := O.width_positive
  value := O.value
  reference := O.reference
  start := start
  test N i := { O.test N i with
    start := start i
    forward_domain := fun z _ small => by
      rw [O.test_domain N i]
      change |z.im| < O.width
      rw [← O.test_width N i]
      exact small }
  test_value N i := O.test_value N i
  test_reference N i := O.test_reference N i
  test_start _ _ := rfl
  test_domain N i := O.test_domain N i
  test_width N i := O.test_width N i
  bound := O.bound
  bound_positive := O.bound_positive
  value_bound := O.value_bound
  slope_bound := O.slope_bound
  jetBound := O.jetBound
  jet_bound := O.jet_bound

/-- Real values near the ordinary point are attained by strip tests at given times, in one box and one neighbourhood
for every backstep; the positive jets are small about every centre from every start on.
Source: `04-calculus.tex:46–57,660–664,695–786`. -/
theorem exists_pointStrips_slow (c : Space r) {near : Set (ComplexSpace r)} (opened : IsOpen near)
    (inside : Blueprint.complexify c ∈ near) :
    ∃ (box : Set (ComplexSpace r)) (N : Set (Space r)), IsCompact box ∧ box ⊆ near ∧ IsOpen N ∧ c ∈ N ∧
      ∀ (back : ℝ), 0 < back → ∀ (κ : Type) (time : κ → ℝ) (v : κ → Space r), (∀ a, v a ∈ N) → ∃ O : StripTests r c κ,
        (∀ a, MapsTo (O.value a) (interpolationStrip O.width) box) ∧ (∀ a, O.reference a (time a) = v a) ∧
        (∀ a, O.start a = time a - back) ∧ ∀ start : κ → ℝ, O.SlowAfter start := by
  obtain ⟨R, large, fit⟩ := Metric.isOpen_iff.mp opened _ inside
  have small : 0 < R / 3 := by linarith
  have boxed : closure (concentricRoom c small).larger ⊆ closedBall (Blueprint.complexify c) (2 * (R / 3)) :=
    closure_ball_subset_closedBall
  have continuous : Continuous (Blueprint.complexify : Space r → ComplexSpace r) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  refine ⟨closure (concentricRoom c small).larger, Blueprint.complexify ⁻¹' ball (Blueprint.complexify c) (R / 3),
    (concentricRoom c small).larger_compact_closure,
    boxed.trans ((closedBall_subset_ball (by linarith)).trans fit), isOpen_ball.preimage continuous,
    mem_ball_self small, fun back positive κ time v near => ?_⟩
  let Q : OrdinaryInterpolationRequest r c := {
    room := concentricRoom c small
    lowerOrder := 0
    matchOrder := 2
    errorOrder := 3
    derivativeOrder := 0
    error_margin := by norm_num
    matched_remainder := by norm_num
    width := 1
    width_positive := one_pos
    backstep := back
    backstep_nonnegative := positive.le
    targetError := 0
    targetError_nonnegative := le_rfl }
  obtain ⟨S⟩ := Packages.ordinary_fixed_jet_interpolation_proof Q
  have radius := S.radius_positive
  let μ : VanishingModulus := {
    value := fun u => S.radius / 2 * Real.exp (-u)
    nonnegative := fun u => by positivity
    tends_zero := by
      simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (S.radius / 2) }
  obtain ⟨moduli, moduliBound⟩ := exists_interpolantJetModuli S μ
  let e (a : κ) : ℝ := min 1 (Real.exp (-time a))
  have ePositive (a : κ) : 0 < e a := lt_min one_pos (Real.exp_pos _)
  let height (a : κ) : ℝ := S.radius / 4 * e a
  have heightPositive (a : κ) : 0 < height a := by have := ePositive a; dsimp only [height]; positivity
  let step : ℝ := min S.scale (S.radius / (4 * (R / 3)))
  have stepPositive : 0 < step := lt_min S.scale_positive (by positivity)
  let jet (a : κ) (l : ℕ) : Space r := if l = 0 then v a else 0
  let datum (a : κ) : OrdinaryInterpolationDatum Q := {
    anchor := time a
    height := height a
    height_ne := (heightPositive a).ne'
    jet := jet a
    value_room := near a
    target := fun j => ∑ l ∈ Finset.range (Q.matchOrder + 1),
      (Complex.I * (height a : ℂ)) ^ l / (l.factorial : ℂ) * (jet a l j : ℂ)
    target_error := by
      rw [sub_self, norm_zero]
      exact mul_nonneg le_rfl (by positivity) }
  have offset (a : κ) : ‖v a - c‖ ≤ R / 3 := by
    refine (pi_norm_le_iff_of_nonneg small.le).mpr fun j => ?_
    have h := (norm_le_pi_norm (Blueprint.complexify (v a) - Blueprint.complexify c) j).trans (mem_ball_iff_norm.mp (near a)).le
    have read : (Blueprint.complexify (v a) - Blueprint.complexify c) j = ((v a j - c j : ℝ) : ℂ) := by simp [Blueprint.complexify]
    rwa [read, Complex.norm_real] at h
  have amplitude (a : κ) : interpolationAmplitude (datum a) (step * e a) ≤ S.radius / 2 * e a := by
    have sizes : interpolationJetSize (datum a) = 0 := by
      change ∑ l ∈ Finset.range (2 + 1), (if l = 0 then 0 else ‖jet a l‖) = 0
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases zero : l = 0
      · rw [if_pos zero]
      · rw [if_neg zero]
        simp [jet, zero]
    have first : step * e a * ‖v a - c‖ ≤ S.radius / 4 * e a := by
      have bounded : step * ‖v a - c‖ ≤ S.radius / 4 := by
        refine (mul_le_mul (min_le_right _ _) (offset a) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        field_simp
      calc step * e a * ‖v a - c‖ = step * ‖v a - c‖ * e a := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right bounded (ePositive a).le
    unfold interpolationAmplitude
    rw [sizes]
    change step * e a * ‖v a - c‖ + 0 + (1 + (0 : ℝ)) * |height a| ^ (3 - 0 - 2) ≤ _
    rw [abs_of_pos (heightPositive a)]
    have power : (height a) ^ (3 - 0 - 2) = height a := by norm_num
    rw [power]
    dsimp only [height]
    linarith
  have eOne (a : κ) : e a ≤ 1 := min_le_left _ _
  let D : TrialData S κ := {
    datum := datum
    bumpScale := fun a => step * e a
    bump_positive := fun a => mul_pos stepPositive (ePositive a)
    bump_le := fun a => (mul_le_of_le_one_right stepPositive.le (eOne a)).trans (min_le_left _ _)
    height_small := fun a => by
      change |height a| < S.radius
      rw [abs_of_pos (heightPositive a)]
      have := mul_le_mul_of_nonneg_left (eOne a) (show 0 ≤ S.radius / 4 by positivity)
      dsimp only [height]
      linarith
    amplitude_small := fun a => by
      refine (amplitude a).trans_lt ?_
      have := mul_le_mul_of_nonneg_left (eOne a) (show 0 ≤ S.radius / 2 by positivity)
      linarith }
  have small (a : κ) : D.amplitude a ≤ μ.value (D.datum a).anchor :=
    (amplitude a).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  refine ⟨interpolantStrips D, interpolantStrips_range D, fun a => ?_, fun a => rfl, fun start j positive =>
    ⟨moduli j, fun a l u _ => moduliBound D small j positive a l u⟩⟩
  funext j
  have value := interpolantStrips_jets D a 0 (Nat.zero_le _) j
  exact Complex.ofReal_injective value

/-- Real values near the ordinary point are attained by strip tests at given times, in one box and one neighbourhood
for every backstep. Source: `04-calculus.tex:46–57,695–786`. -/
theorem exists_pointStrips_uniform (c : Space r) {near : Set (ComplexSpace r)} (opened : IsOpen near)
    (inside : Blueprint.complexify c ∈ near) :
    ∃ (box : Set (ComplexSpace r)) (N : Set (Space r)), IsCompact box ∧ box ⊆ near ∧ IsOpen N ∧ c ∈ N ∧
      ∀ (back : ℝ), 0 < back → ∀ (κ : Type) (time : κ → ℝ) (v : κ → Space r), (∀ a, v a ∈ N) → ∃ O : StripTests r c κ,
        (∀ a, MapsTo (O.value a) (interpolationStrip O.width) box) ∧ (∀ a, O.reference a (time a) = v a) ∧
        (∀ a, O.start a = time a - back) ∧ ∀ centre : κ → ℝ, O.SlowAbout centre O.start := by
  obtain ⟨box, N, compact, fit, open', inside', strips⟩ := exists_pointStrips_slow c opened inside
  refine ⟨box, N, compact, fit, open', inside', fun back positive κ time v near => ?_⟩
  obtain ⟨O, range, value, start, slow⟩ := strips back positive κ time v near
  exact ⟨O, range, value, start, fun centre => (slow O.start).slowAbout centre⟩

/-- Real values near the ordinary point are attained by strip tests at given times.
Source: `04-calculus.tex:46–57,695–786`. -/
theorem exists_pointStrips (c : Space r) {near : Set (ComplexSpace r)} (opened : IsOpen near)
    (inside : Blueprint.complexify c ∈ near) {back : ℝ} (positive : 0 < back) :
    ∃ (box : Set (ComplexSpace r)) (N : Set (Space r)), IsCompact box ∧ box ⊆ near ∧ IsOpen N ∧ c ∈ N ∧
      ∀ (κ : Type) (time : κ → ℝ) (v : κ → Space r), (∀ a, v a ∈ N) → ∃ O : StripTests r c κ,
        (∀ a, MapsTo (O.value a) (interpolationStrip O.width) box) ∧ (∀ a, O.reference a (time a) = v a) ∧
        (∀ a, O.start a = time a - back) ∧ ∀ centre : κ → ℝ, O.SlowAbout centre O.start := by
  obtain ⟨box, N, compact, fit, open', inside', strips⟩ := exists_pointStrips_uniform c opened inside
  exact ⟨box, N, compact, fit, open', inside', strips back positive⟩

#print axioms exists_pointStrips_slow
#print axioms exists_pointStrips_uniform
#print axioms exists_pointStrips

end Hilbert16.CleanRoom
