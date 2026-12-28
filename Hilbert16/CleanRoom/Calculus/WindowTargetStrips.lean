import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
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
import Hilbert16.CleanRoom.Calculus.JetStrips
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TwoSidedInterpolation
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SelectedAffine
/-! # Target interpolation with small jets on the original anchor windows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open Hilbert16.InversePackets.DatumEstimates
  (interpolationRealForm interpolationComplexForm interpolation_selected_affine)
open scoped Topology ContDiff

variable {r : ℕ}

private theorem dilated_mem {w s : ℝ} (positive : 0 < s) {z : ℂ} (inside : z ∈ interpolationStrip (w / s)) :
    (s : ℂ) * z ∈ interpolationStrip w := by
  change |((s : ℂ) * z).im| < w
  have h : |z.im| < w / s := inside
  rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos positive]
  rwa [lt_div_iff₀' positive] at h

/-- Interpolate bounded real jets and a complex target in a fixed strip. When the data
are small at columns near the original anchors, the trial jets are small on the
anchor windows from any selected start.
Source: `04-calculus.tex:46–57,660–664,695–786`. -/
theorem exists_windowTargetStrips_room (c : Space r) (room : OrdinaryRoom r c) :
      ∀ (J : ℕ) (M E : ℝ), 0 < M → 0 ≤ E → ∃ back least : ℝ, 0 < back ∧ back ≤ 1 ∧ 0 < least ∧
        ∀ (κ : Type) (point : κ → ℂ) (v : κ → ℕ → Space r) (target : κ → ComplexSpace r),
          (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) → (∀ a, Blueprint.complexify (v a 0) ∈ room.smaller) →
          (∀ a e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ M) →
          (∀ a, ‖target a - (fun j => ∑ l ∈ Finset.range (J + 2 + 1),
            (Complex.I * ((point a).im : ℂ)) ^ l / (l.factorial : ℂ) * (v a l j : ℂ))‖ ≤
              E * |(point a).im| ^ (J + 3)) →
          ∃ O : StripTests r c κ, O.width = back ∧
            (∀ a, MapsTo (O.value a) (interpolationStrip O.width) room.larger) ∧
            (∀ a, point a ∈ interpolationStrip O.width ∧ O.value a (point a) = target a) ∧
            (∀ a e, e ≤ J → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re = (v a e j : ℂ)) ∧
            (∀ a, O.start a = (point a).re - back) ∧
            (∀ a (w : Space r), interpolationRealForm w (v a 0) = interpolationRealForm w c →
              (∀ e, 0 < e → e ≤ J + 2 → interpolationRealForm w (v a e) = 0) →
              interpolationComplexForm w (target a) = (interpolationRealForm w c : ℂ) →
              ∀ z, interpolationComplexForm w (O.value a z) = (interpolationRealForm w c : ℂ)) ∧
            (∀ centre : κ → ℝ, (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - centre a| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ modulus.value (point a).re) →
                  ∀ start : κ → ℝ, O.SlowAbout centre start) ∧
            ((∃ modulus : VanishingModulus, ∀ a, |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ modulus.value (point a).re) →
              ∀ start : κ → ℝ, O.SlowAfter start) := by
  intro J M E positive nonneg
  obtain ⟨ρ, ρPositive, boundedRoom⟩ : ∃ ρ : ℝ, 0 < ρ ∧ room.smaller ⊆ ball (Blueprint.complexify c) ρ := by
    obtain ⟨ρ, hρ⟩ := room.compact_closure.isBounded.subset_ball (Blueprint.complexify c)
    exact ⟨max ρ 1, zero_lt_one.trans_le (le_max_right _ _),
      subset_closure.trans (hρ.trans (ball_subset_ball (le_max_left _ _)))⟩
  let Q : OrdinaryInterpolationRequest r c := {
    room := room
    lowerOrder := J
    matchOrder := J + 2
    errorOrder := J + 3
    derivativeOrder := 0
    error_margin := by omega
    matched_remainder := by omega
    width := 1
    width_positive := one_pos
    backstep := 1
    backstep_nonnegative := zero_le_one
    targetError := E
    targetError_nonnegative := nonneg }
  obtain ⟨S⟩ := Packages.ordinary_fixed_jet_interpolation_proof Q
  have radius := S.radius_positive
  -- the dilation which makes the given jets small
  let s : ℝ := max 1 (8 * (J + 3) * M / S.radius)
  have sOne : 1 ≤ s := le_max_left _ _
  have sPositive : 0 < s := zero_lt_one.trans_le sOne
  have total : (J + 3 : ℝ) * (M / s) ≤ S.radius / 8 := by
    have h : 8 * (J + 3) * M / S.radius ≤ s := le_max_right _ _
    rw [div_le_iff₀ radius] at h
    rw [mul_div_assoc', div_le_iff₀ sPositive]
    linarith
  let slack : ℝ := min (S.radius / (8 * (1 + E))) (1 / 2)
  have slackPositive : 0 < slack := lt_min (by positivity) (by norm_num)
  refine ⟨1 / s, slack / s, by positivity, (div_le_one sPositive).mpr sOne, by positivity,
    fun κ point v target nonreal low near bounded error => ?_⟩
  let e₀ (a : κ) : ℝ := min 1 (Real.exp (-(point a).re))
  have ePositive (a : κ) : 0 < e₀ a := lt_min one_pos (Real.exp_pos _)
  have eOne (a : κ) : e₀ a ≤ 1 := min_le_left _ _
  let height (a : κ) : ℝ := s * (point a).im
  have heightAbs (a : κ) : |height a| = s * |(point a).im| := by
    dsimp only [height]
    rw [abs_mul, abs_of_pos sPositive]
  have heightSmall (a : κ) : |height a| ≤ slack := by
    rw [heightAbs]
    have h := low a
    rw [le_div_iff₀' sPositive] at h
    exact h
  have heightCost (a : κ) : (1 + E) * |height a| ≤ S.radius / 8 := by
    have h := (heightSmall a).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  let step : ℝ := min S.scale (S.radius / (4 * ρ))
  have stepPositive : 0 < step := lt_min S.scale_positive (by positivity)
  let jet (a : κ) (l : ℕ) : Space r := (s ^ l)⁻¹ • v a l
  have jetZero (a : κ) : jet a 0 = v a 0 := by simp [jet]
  have cancel (l : ℕ) : (s : ℂ) ^ l ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr sPositive.ne')
  have terms (a : κ) (j : Fin r) (l : ℕ) :
      (Complex.I * (height a : ℂ)) ^ l / (l.factorial : ℂ) * (jet a l j : ℂ) =
        (Complex.I * ((point a).im : ℂ)) ^ l / (l.factorial : ℂ) * (v a l j : ℂ) := by
    have factorial : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    simp only [jet, height, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
    have unit := cancel l
    rw [show Complex.I * ((s : ℂ) * ((point a).im : ℂ)) = (s : ℂ) * (Complex.I * ((point a).im : ℂ)) by ring, mul_pow]
    field_simp
  let datum (a : κ) : OrdinaryInterpolationDatum Q := {
    anchor := s * (point a).re
    height := height a
    height_ne := mul_ne_zero sPositive.ne' (nonreal a)
    jet := jet a
    value_room := by
      rw [jetZero]
      exact near a
    target := target a
    target_error := by
      change ‖target a - (fun j => ∑ l ∈ Finset.range (J + 2 + 1),
        (Complex.I * (height a : ℂ)) ^ l / (l.factorial : ℂ) * (jet a l j : ℂ))‖ ≤ E * |height a| ^ (J + 3)
      simp only [terms]
      refine (error a).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ _) nonneg)
      rw [heightAbs]
      exact le_mul_of_one_le_left (abs_nonneg _) sOne }
  have offset (a : κ) : ‖v a 0 - c‖ ≤ ρ := by
    refine (pi_norm_le_iff_of_nonneg ρPositive.le).mpr fun j => ?_
    have h := (norm_le_pi_norm (Blueprint.complexify (v a 0) - Blueprint.complexify c) j).trans
      (mem_ball_iff_norm.mp (boundedRoom (near a))).le
    have read : (Blueprint.complexify (v a 0) - Blueprint.complexify c) j = ((v a 0 j - c j : ℝ) : ℂ) := by
      simp [Blueprint.complexify]
    rwa [read, Complex.norm_real] at h
  -- the amplitude of a datum with positive jets at most `δ`
  have amplitude (a : κ) {δ : ℝ} (nonneg : 0 ≤ δ) (jets : ∀ e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ δ) :
      interpolationAmplitude (datum a) (step * e₀ a) ≤
        S.radius / 4 * e₀ a + (J + 3) * (δ / s) + (1 + E) * |height a| := by
    have each (l : ℕ) (low : l ∈ Finset.range (J + 2 + 1)) : (if l = 0 then 0 else ‖jet a l‖) ≤ δ / s := by
      have positiveRatio : 0 ≤ δ / s := by positivity
      by_cases zero : l = 0
      · rwa [if_pos zero]
      · rw [if_neg zero]
        simp only [jet, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg sPositive.le]
        rw [inv_mul_eq_div]
        refine div_le_div₀ nonneg (jets l (Nat.pos_of_ne_zero zero) (Nat.le_of_lt_succ (Finset.mem_range.mp low)))
          sPositive ?_
        exact le_self_pow₀ sOne zero
    have sizes : interpolationJetSize (datum a) ≤ (J + 3) * (δ / s) := by
      change ∑ l ∈ Finset.range (J + 2 + 1), (if l = 0 then 0 else ‖jet a l‖) ≤ _
      refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have first : step * e₀ a * ‖jet a 0 - c‖ ≤ S.radius / 4 * e₀ a := by
      have bounded : step * ‖jet a 0 - c‖ ≤ S.radius / 4 := by
        rw [jetZero]
        refine (mul_le_mul (min_le_right _ _) (offset a) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        field_simp
      calc step * e₀ a * ‖jet a 0 - c‖ = step * ‖jet a 0 - c‖ * e₀ a := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right bounded (ePositive a).le
    have power : |height a| ^ (J + 3 - J - 2) = |height a| := by
      rw [show J + 3 - J - 2 = 1 by omega, pow_one]
    unfold interpolationAmplitude
    change step * e₀ a * ‖jet a 0 - c‖ + interpolationJetSize (datum a) +
      (1 + E) * |height a| ^ (J + 3 - J - 2) ≤ _
    rw [power]
    linarith
  have quarter (a : κ) : S.radius / 4 * e₀ a ≤ S.radius / 4 := by
    have := mul_le_mul_of_nonneg_left (eOne a) (show 0 ≤ S.radius / 4 by positivity)
    linarith
  let D : TrialData S κ := {
    datum := datum
    bumpScale := fun a => step * e₀ a
    bump_positive := fun a => mul_pos stepPositive (ePositive a)
    bump_le := fun a => (mul_le_of_le_one_right stepPositive.le (eOne a)).trans (min_le_left _ _)
    height_small := fun a => by
      change |height a| < S.radius
      have h := heightCost a
      have grow : |height a| ≤ (1 + E) * |height a| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
      linarith
    amplitude_small := fun a => by
      have := amplitude a positive.le (bounded a)
      linarith [quarter a, heightCost a] }
  let I := interpolantStrips D
  have placed (a : κ) : (s : ℂ) * point a = interpolationPoint (datum a) := by
    apply Complex.ext <;> simp [interpolationPoint, datum, height]
  have strip (a : κ) : point a ∈ interpolationStrip (I.width / s) := by
    change |(point a).im| < 1 / s
    rw [lt_div_iff₀' sPositive, ← heightAbs]
    have := (heightSmall a).trans (min_le_right _ _)
    linarith
  refine ⟨I.dilate sPositive, rfl, fun a z hz => (D.sel a).ordinary_range _ (dilated_mem sPositive hz),
    fun a => ⟨strip a, ?_⟩, fun a e low j => ?_, fun a => ?_, fun a w zero jets aim z => ?_, fun centre windows start => ?_, ?_⟩
  · change I.value a ((s : ℂ) * point a) = target a
    rw [placed]
    exact interpolantStrips_target D a
  · have value := interpolantStrips_jets D a e low j
    change realJet e (fun t => (I.reference a (s * t) j : ℂ)) (point a).re = _
    change realJet e (fun t => (I.reference a t j : ℂ)) (s * (point a).re) = ((jet a e j : ℝ) : ℂ) at value
    rw [realJet_dilate (I.reference_smooth a j), value]
    simp only [jet, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
    have unit := cancel e
    field_simp
  · change (s * (point a).re - 1) / s = (point a).re - 1 / s
    field_simp
  · change interpolationComplexForm w ((D.sel a).test.value ((s : ℂ) * z)) = _
    refine interpolation_selected_affine (datum a) w S.scale_positive (D.sel a) ?_ ?_ ?_ aim _
    · change |S.scale * height a| < Real.pi / 2
      have h := (heightSmall a).trans (min_le_right _ _)
      have wide : S.scale * 1 ≤ Real.pi / 8 := scale_width S
      rw [abs_mul, abs_of_pos S.scale_positive]
      have : S.scale * |height a| ≤ S.scale * (1 / 2) := mul_le_mul_of_nonneg_left h S.scale_positive.le
      linarith [Real.pi_pos]
    · change interpolationRealForm w (jet a 0) = _
      rw [jetZero]
      exact zero
    · intro e positive high
      change interpolationRealForm w ((s ^ e)⁻¹ • v a e) = 0
      rw [map_smul, jets e positive high, smul_zero]
  · have starts : (fun a => (s * start a) / s) = start := by
      funext a
      field_simp
    rw [← starts]
    refine StripTests.SlowAbout.dilate (start := fun a => s * start a) sPositive ?_
    refine interpolantStrips_slowOnAnchorWindows D _ (fun L => ?_) _
    obtain ⟨modulus, window⟩ := windows L
    refine ⟨{
      value := fun w => S.radius / 4 * Real.exp (-(w / s)) + (J + 3) * (modulus.value (w / s) / s) +
        (1 + E) * (s * modulus.value (w / s))
      nonnegative := fun w => by
        have := modulus.nonnegative (w / s)
        positivity
      tends_zero := by
        have scaled : Tendsto (fun w : ℝ => w / s) atTop atTop := tendsto_id.atTop_div_const sPositive
        have limit := modulus.tends_zero.comp scaled
        have first := (Real.tendsto_exp_neg_atTop_nhds_zero.comp scaled).const_mul (S.radius / 4)
        have second := (limit.div_const s).const_mul ((J : ℝ) + 3)
        have third := (limit.const_mul s).const_mul (1 + E)
        have total := (first.add second).add third
        simp only [mul_zero, zero_div, add_zero] at total
        exact total }, fun a close => ?_⟩
    have closer : |(point a).re - centre a| ≤ L := by
      have h : |s * (point a).re - s * centre a| ≤ L := close
      rw [← mul_sub, abs_mul, abs_of_pos sPositive] at h
      exact (le_mul_of_one_le_left (abs_nonneg _) sOne).trans h
    obtain ⟨quiet, slowly⟩ := window a closer
    have h := amplitude a (modulus.nonnegative (point a).re) slowly
    have back : s * (point a).re / s = (point a).re := by field_simp
    change interpolationAmplitude (datum a) (step * e₀ a) ≤
      S.radius / 4 * Real.exp (-(s * (point a).re / s)) + (J + 3) * (modulus.value (s * (point a).re / s) / s) +
        (1 + E) * (s * modulus.value (s * (point a).re / s))
    rw [back]
    have cap : S.radius / 4 * e₀ a ≤ S.radius / 4 * Real.exp (-(point a).re) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have level : (1 + E) * |height a| ≤ (1 + E) * (s * modulus.value (point a).re) := by
      rw [heightAbs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left quiet sPositive.le) (by linarith)
    linarith
  · -- with one modulus at every point, the jets are at most one modulus at every time
    rintro ⟨modulus, bound⟩ start
    let μ : VanishingModulus := {
      value := fun w => S.radius / 4 * Real.exp (-(w / s)) + (J + 3) * (modulus.value (w / s) / s) +
        (1 + E) * (s * modulus.value (w / s))
      nonnegative := fun w => by
        have := modulus.nonnegative (w / s)
        positivity
      tends_zero := by
        have scaled : Tendsto (fun w : ℝ => w / s) atTop atTop := tendsto_id.atTop_div_const sPositive
        have limit := modulus.tends_zero.comp scaled
        have first := (Real.tendsto_exp_neg_atTop_nhds_zero.comp scaled).const_mul (S.radius / 4)
        have second := (limit.div_const s).const_mul ((J : ℝ) + 3)
        have third := (limit.const_mul s).const_mul (1 + E)
        have total := (first.add second).add third
        simp only [mul_zero, zero_div, add_zero] at total
        exact total }
    obtain ⟨moduli, paid⟩ := exists_interpolantJetModuli S μ
    have amplitudeμ (a : κ) : D.amplitude a ≤ μ.value (D.datum a).anchor := by
      obtain ⟨quiet, slowly⟩ := bound a
      have h := amplitude a (modulus.nonnegative (point a).re) slowly
      have back : s * (point a).re / s = (point a).re := by field_simp
      change interpolationAmplitude (datum a) (step * e₀ a) ≤
        S.radius / 4 * Real.exp (-(s * (point a).re / s)) + (J + 3) * (modulus.value (s * (point a).re / s) / s) +
          (1 + E) * (s * modulus.value (s * (point a).re / s))
      rw [back]
      have cap : S.radius / 4 * e₀ a ≤ S.radius / 4 * Real.exp (-(point a).re) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have level : (1 + E) * |height a| ≤ (1 + E) * (s * modulus.value (point a).re) := by
        rw [heightAbs]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left quiet sPositive.le) (by linarith)
      linarith
    intro e positive
    refine ⟨{
      value := fun u => s ^ e * (moduli e).value (s * u)
      nonnegative := fun u => mul_nonneg (pow_nonneg sPositive.le _) ((moduli e).nonnegative _)
      tends_zero := by
        have h := ((moduli e).tends_zero.comp (tendsto_id.const_mul_atTop sPositive)).const_mul (s ^ e)
        rw [mul_zero] at h
        exact h }, fun a j u _ => ?_⟩
    change ‖realJet e (fun t => (I.reference a (s * t) j : ℂ)) u‖ ≤ s ^ e * (moduli e).value (s * u)
    rw [realJet_dilate (I.reference_smooth a j), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg sPositive.le]
    exact mul_le_mul_of_nonneg_left (paid D amplitudeμ e positive a j (s * u)) (pow_nonneg sPositive.le _)

/-- Interpolate bounded real jets and a complex target in a fixed strip. When the data
are small at columns near the original anchors, the trial jets are small on the
anchor windows from any selected start.
Source: `04-calculus.tex:46–57,660–664,695–786`. -/
theorem exists_windowTargetStrips_ball (c : Space r) {near : Set (ComplexSpace r)} {R : ℝ} (large : 0 < R)
    (fit : ball (Blueprint.complexify c) R ⊆ near) :
    ∃ box : Set (ComplexSpace r), IsCompact box ∧ box ⊆ near ∧
      ∀ (J : ℕ) (M E : ℝ), 0 < M → 0 ≤ E → ∃ back least : ℝ, 0 < back ∧ back ≤ 1 ∧ 0 < least ∧
        ∀ (κ : Type) (point : κ → ℂ) (v : κ → ℕ → Space r) (target : κ → ComplexSpace r),
          (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) → (∀ a, Blueprint.complexify (v a 0) ∈ ball (Blueprint.complexify c) (R / 3)) →
          (∀ a e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ M) →
          (∀ a, ‖target a - (fun j => ∑ l ∈ Finset.range (J + 2 + 1),
            (Complex.I * ((point a).im : ℂ)) ^ l / (l.factorial : ℂ) * (v a l j : ℂ))‖ ≤
              E * |(point a).im| ^ (J + 3)) →
          ∃ O : StripTests r c κ, O.width = back ∧
            (∀ a, MapsTo (O.value a) (interpolationStrip O.width) box) ∧
            (∀ a, point a ∈ interpolationStrip O.width ∧ O.value a (point a) = target a) ∧
            (∀ a e, e ≤ J → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re = (v a e j : ℂ)) ∧
            (∀ a, O.start a = (point a).re - back) ∧
            (∀ centre : κ → ℝ, (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - centre a| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ modulus.value (point a).re) →
                  ∀ start : κ → ℝ, O.SlowAbout centre start) ∧
            ((∃ modulus : VanishingModulus, ∀ a, |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ modulus.value (point a).re) →
              ∀ start : κ → ℝ, O.SlowAfter start) := by
  have small : 0 < R / 3 := by linarith
  let room := concentricRoom c small
  have boxed : closure room.larger ⊆ closedBall (Blueprint.complexify c) (2 * (R / 3)) :=
    closure_ball_subset_closedBall
  refine ⟨closure room.larger, room.larger_compact_closure,
    boxed.trans ((closedBall_subset_ball (by linarith)).trans fit), fun J M E positive nonneg => ?_⟩
  obtain ⟨back, least, back0, back1, least0, make⟩ := exists_windowTargetStrips_room c room J M E positive nonneg
  refine ⟨back, least, back0, back1, least0, fun κ point v target nonreal low near bounded error => ?_⟩
  obtain ⟨O, width, range, hits, jets, start, _, window, global⟩ :=
    make κ point v target nonreal low near bounded error
  exact ⟨O, width, fun a z hz => subset_closure (range a hz), hits, jets, start, window, global⟩

#print axioms exists_windowTargetStrips_room
#print axioms exists_windowTargetStrips_ball

end Hilbert16.CleanRoom
