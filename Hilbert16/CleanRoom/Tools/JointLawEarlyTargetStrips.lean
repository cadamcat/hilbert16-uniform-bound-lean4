import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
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
import Hilbert16.CleanRoom.Calculus.TargetStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SelectedAffine
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.AdmittedTrialModulus
/-! # Strip tests through complex targets from an earlier start

The interpolants are defined on the whole strip. Their positive jets are bounded by their amplitudes everywhere, so they
are slow from any fixed step before their anchors as well. The strip tests through complex targets therefore start as
far before the targets as asked. They keep every real affine equation of their jets and their target.
Source: `04-calculus.tex:46–57,695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open Hilbert16.InversePackets.DatumEstimates (interpolationRealForm interpolationComplexForm
  interpolationComplexForm_real interpolation_selected_affine)
open scoped Topology ContDiff Real Nat

/-- Steps back for each member which keep the stepped times within a window of the centres whenever the stepped times
lie within a window of them: a member which starts near its centre has its time near it.
Source: `04-calculus.tex:46–57`. -/
def ShiftReach {κ : Type} (time shift centre : κ → ℝ) : Prop :=
  ∀ L : ℝ, ∃ L' : ℝ, ∀ a, time a - shift a ≤ centre a + L → time a - centre a ≤ L'

/-- One step for all members reaches. -/
theorem ShiftReach.const {κ : Type} (time centre : κ → ℝ) (shift : ℝ) :
    ShiftReach time (fun _ => shift) centre :=
  fun L => ⟨L + shift, fun _ h => by linarith⟩

/-- Steps which reach on a scaled time reach on the time. -/
theorem ShiftReach.scale {κ : Type} {time shift centre : κ → ℝ} (h : ShiftReach time shift centre) {s : ℝ}
    (positive : 0 < s) : ShiftReach (fun a => s * time a) (fun a => s * shift a) (fun a => s * centre a) := by
  intro L
  obtain ⟨L', reach⟩ := h (L / s)
  refine ⟨s * L', fun a near => ?_⟩
  dsimp only at near ⊢
  have unit : s * (L / s) = L := by field_simp
  have h' : time a - shift a ≤ centre a + L / s := by
    have scaled : s * (time a - shift a) ≤ s * (centre a + L / s) := by
      rw [mul_add, unit, mul_sub]
      exact near
    exact le_of_mul_le_mul_left scaled positive
  have bound := mul_le_mul_of_nonneg_left (reach a h') positive.le
  rw [mul_sub] at bound
  exact bound

/-- Steps at most a fixed step and half the distance of the time from its centre reach. -/
theorem ShiftReach.of_half {κ : Type} {time shift centre : κ → ℝ} {c : ℝ}
    (half : ∀ a, shift a ≤ c + (time a - centre a) / 2) : ShiftReach time shift centre :=
  fun L => ⟨2 * (L + c), fun a near => by linarith [half a]⟩

section Interpolants

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q} {ι : Type}
  (D : TrialData S ι)

/-- Slowness of interpolants from a step before their starts, one step for each member: a member which starts within a
window of its centre has its anchor within a wider window of it. Source: `04-calculus.tex:46–57,751–786`. -/
theorem interpolantStrips_slow_early (centre : ι → ℝ) {shift : ι → ℝ}
    (reaches : ShiftReach (fun i => (D.datum i).anchor) shift centre)
    (small : ∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ i, |(D.datum i).anchor - centre i| ≤ L →
      D.amplitude i ≤ modulus.value (D.datum i).anchor) :
    (interpolantStrips D).SlowAbout centre (fun i => (interpolantStrips D).start i - shift i) := by
  intro L a positive
  obtain ⟨far, farNonneg, tail⟩ := interpolant_jet_far S a positive
  obtain ⟨wide, widely⟩ := reaches (L + |Q.backstep|)
  have constant := interpolantJetConstant_nonneg S a
  let jet : ι × Fin n → ℝ → ℝ := fun p u =>
    ‖realJet a (fun w => ((D.sel p.1).test.real_reference w p.2 : ℂ)) u‖
  classical
  obtain ⟨modulus, paid⟩ := exists_familyModulus
    (fun p u => if (D.datum p.1).anchor - Q.backstep - shift p.1 ≤ u ∧ |u - centre p.1| ≤ L then jet p u else 0)
    (fun p u => by
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl)
    (interpolantJetConstant S a * S.radius)
    (fun p u => by
      split_ifs
      · exact (interpolant_jet_le D a positive p.1 p.2 u).trans
          (mul_le_mul_of_nonneg_left (D.amplitude_small p.1).le constant)
      · exact mul_nonneg constant S.radius_positive.le)
    (fun ε tolerance => by
      let reach : ℝ := max (2 * Q.width) 1 + far / ε
      have quotient : 0 ≤ far / ε := by positivity
      have one : 1 ≤ max (2 * Q.width) 1 := le_max_right _ _
      obtain ⟨window, least⟩ := small (max wide (L + reach))
      obtain ⟨V, late⟩ := eventually_atTop.1 (window.tends_zero.eventually
        (gt_mem_nhds (show (0 : ℝ) < ε / (interpolantJetConstant S a + 1) by positivity)))
      refine ⟨V + reach, fun p u after => ?_⟩
      split_ifs with inside
      swap
      · exact tolerance.le
      by_cases distance : reach ≤ u - (D.datum p.1).anchor
      · refine (tail D p.1 p.2 u ((le_add_of_nonneg_right quotient).trans distance)).trans ?_
        have pos : 0 < u - (D.datum p.1).anchor := by linarith
        rw [div_le_iff₀ pos, ← div_le_iff₀' tolerance]
        linarith
      · have before := not_le.mp distance
        have near : |(D.datum p.1).anchor - centre p.1| ≤ max wide (L + reach) := by
          have first := abs_le.mp inside.2
          have back := le_abs_self Q.backstep
          have upper := widely p.1 (by linarith [inside.1])
          rw [abs_le]
          constructor
          · linarith [le_max_right wide (L + reach)]
          · exact upper.trans (le_max_left _ _)
        refine (interpolant_jet_le D a positive p.1 p.2 u).trans ?_
        have amplitude := (least p.1 near).trans (late _ (by linarith)).le
        calc interpolantJetConstant S a * D.amplitude p.1
            ≤ (interpolantJetConstant S a + 1) * (ε / (interpolantJetConstant S a + 1)) :=
              mul_le_mul (by linarith) amplitude (D.amplitude_nonneg p.1) (by linarith)
          _ = ε := by field_simp)
  refine ⟨modulus, fun i j u past near => ?_⟩
  have h := paid (i, j) u
  dsimp only at h
  rw [if_pos ⟨by change (D.datum i).anchor - Q.backstep - shift i ≤ u at past; exact past, near⟩] at h
  exact h

end Interpolants

/-- Strip tests with an earlier start, by a step for each member. The tests are defined on the whole strip, so only the
start changes. Source: `04-calculus.tex:46–57,695–786`. -/
def StripTests.earlierBy {r : ℕ} {c : Space r} {κ : Type} (O : StripTests r c κ) (shift : κ → ℝ) :
    StripTests r c κ where
  width := O.width
  width_positive := O.width_positive
  value := O.value
  reference := O.reference
  start a := O.start a - shift a
  test N a := {
    O.test N a with
    start := O.start a - shift a
    forward_domain := fun z _ inside => by
      rw [O.test_domain N a]
      change |z.im| < O.width
      rwa [O.test_width N a] at inside }
  test_value N a := O.test_value N a
  test_reference N a := O.test_reference N a
  test_start _ _ := rfl
  test_domain N a := O.test_domain N a
  test_width N a := O.test_width N a
  bound := O.bound
  bound_positive := O.bound_positive
  value_bound := O.value_bound
  slope_bound := O.slope_bound
  jetBound := O.jetBound
  jet_bound := O.jet_bound

/-- Strip tests with an earlier start. The tests are defined on the whole strip, so only the start changes.
Source: `04-calculus.tex:46–57,695–786`. -/
def StripTests.earlier {r : ℕ} {c : Space r} {κ : Type} (O : StripTests r c κ) {shift : ℝ} (nonneg : 0 ≤ shift) :
    StripTests r c κ where
  width := O.width
  width_positive := O.width_positive
  value := O.value
  reference := O.reference
  start a := O.start a - shift
  test N a := {
    O.test N a with
    start := O.start a - shift
    forward_domain := fun z _ inside => by
      rw [O.test_domain N a]
      change |z.im| < O.width
      rwa [O.test_width N a] at inside }
  test_value N a := O.test_value N a
  test_reference N a := O.test_reference N a
  test_start _ _ := rfl
  test_domain N a := O.test_domain N a
  test_width N a := O.test_width N a
  bound := O.bound
  bound_positive := O.bound_positive
  value_bound := O.value_bound
  slope_bound := O.slope_bound
  jetBound := O.jetBound
  jet_bound := O.jet_bound

variable {r : ℕ}

private theorem dilated_mem_early {w s : ℝ} (positive : 0 < s) {z : ℂ} (inside : z ∈ interpolationStrip (w / s)) :
    (s : ℂ) * z ∈ interpolationStrip w := by
  change |((s : ℂ) * z).im| < w
  have h : |z.im| < w / s := inside
  rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos positive]
  rwa [lt_div_iff₀' positive] at h

/-- Bounded real jets with values in the smaller part of an ordinary room and a complex target within a fixed multiple of
the Taylor error are attained by strip tests with values in the larger part, at all sufficiently small heights. The width of
the strips is at most one and equals the step back to the start. Every real affine equation of the jets and the target holds
for all values. With heights and jets at most one vanishing modulus at all points, the strips are slow after every
start. Source: `04-calculus.tex:46–57,660–664,695–786`. -/
theorem exists_targetStrips_room_after (c : Space r) (room : OrdinaryRoom r c) :
    ∀ (J : ℕ) (M E : ℝ), 0 < M → 0 ≤ E → ∃ back least : ℝ, 0 < back ∧ back ≤ 1 ∧ 0 < least ∧
      ∀ (κ : Type) (shift : κ → ℝ), (∀ a, 0 ≤ shift a) → ∀ (point : κ → ℂ) (v : κ → ℕ → Space r) (target : κ → ComplexSpace r),
        (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) → (∀ a, Blueprint.complexify (v a 0) ∈ room.smaller) →
        (∀ a e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ M) →
        (∀ a, ‖target a - (fun j => ∑ l ∈ Finset.range (J + 2 + 1),
          (Complex.I * ((point a).im : ℂ)) ^ l / (l.factorial : ℂ) * (v a l j : ℂ))‖ ≤
            E * |(point a).im| ^ (J + 3)) →
        ∃ O : StripTests r c κ, O.width = back ∧
          (∀ a, MapsTo (O.value a) (interpolationStrip O.width) room.larger) ∧
          (∀ a, point a ∈ interpolationStrip O.width ∧ O.value a (point a) = target a) ∧
          (∀ a e, e ≤ J → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re = (v a e j : ℂ)) ∧
          (∀ a, O.start a = (point a).re - back - shift a) ∧
          (∀ a (w : Space r), interpolationRealForm w (v a 0) = interpolationRealForm w c →
            (∀ e, 0 < e → e ≤ J + 2 → interpolationRealForm w (v a e) = 0) →
            interpolationComplexForm w (target a) = (interpolationRealForm w c : ℂ) →
            ∀ z, interpolationComplexForm w (O.value a z) = (interpolationRealForm w c : ℂ)) ∧
          (∀ centre : κ → ℝ, ShiftReach (fun a => (point a).re) shift centre →
            (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - centre a| ≤ L →
            |(point a).im| ≤ modulus.value (point a).re ∧
              ∀ e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ modulus.value (point a).re) → O.SlowAbout centre O.start) ∧
          ((∃ modulus : VanishingModulus, ∀ a, |(point a).im| ≤ modulus.value (point a).re ∧
              ∀ e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ modulus.value (point a).re) →
            (∀ start : κ → ℝ, O.SlowAfter start) ∧ ∃ slope : VanishingModulus, ∀ a z,
              z ∈ interpolationStrip O.width → ‖deriv (O.value a) z‖ ≤ slope.value (point a).re) := by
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
    fun κ shift shiftNonneg point v target nonreal low near bounded error => ?_⟩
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
  refine ⟨(I.dilate sPositive).earlierBy shift, rfl, fun a z hz => (D.sel a).ordinary_range _ (dilated_mem_early sPositive hz),
    fun a => ⟨strip a, ?_⟩, fun a e low j => ?_, fun a => ?_, fun a w zero jets aim z => ?_, fun centre reaches windows => ?_,
    ?_⟩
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
  · change (s * (point a).re - 1) / s - shift a = (point a).re - 1 / s - shift a
    field_simp
  · change interpolationComplexForm w ((D.sel a).test.value ((s : ℂ) * z)) = _
    refine interpolation_selected_affine (datum a) w S.scale_positive (D.sel a) ?_ ?_ ?_ aim _
    · change |S.scale * height a| < π / 2
      have h := (heightSmall a).trans (min_le_right _ _)
      have wide : S.scale * 1 ≤ π / 8 := scale_width S
      rw [abs_mul, abs_of_pos S.scale_positive]
      have : S.scale * |height a| ≤ S.scale * (1 / 2) := mul_le_mul_of_nonneg_left h S.scale_positive.le
      linarith [Real.pi_pos]
    · change interpolationRealForm w (jet a 0) = _
      rw [jetZero]
      exact zero
    · intro e positive high
      change interpolationRealForm w ((s ^ e)⁻¹ • v a e) = 0
      rw [map_smul, jets e positive high, smul_zero]
  · have form : (fun a => ((I.dilate sPositive).earlierBy shift).start a) =
        fun a => (I.start a - s * shift a) / s := by
      funext a
      change I.start a / s - shift a = _
      field_simp
    change ((I.dilate sPositive).earlierBy shift).SlowAbout centre
      (fun a => ((I.dilate sPositive).earlierBy shift).start a)
    rw [form]
    change (I.dilate sPositive).SlowAbout centre fun a => (I.start a - s * shift a) / s
    refine StripTests.SlowAbout.dilate (start := fun a => I.start a - s * shift a) sPositive ?_
    refine interpolantStrips_slow_early D _ (reaches.scale sPositive) fun L => ?_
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
    rintro ⟨modulus, bound⟩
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
    refine ⟨fun start e positive => ?_, ⟨{
      value := fun u => s * (S.constant * μ.value (s * u))
      nonnegative := fun u => mul_nonneg sPositive.le (mul_nonneg S.constant_positive.le (μ.nonnegative _))
      tends_zero := by
        have h := ((μ.tends_zero.comp (tendsto_id.const_mul_atTop sPositive)).const_mul S.constant).const_mul s
        simp only [mul_zero] at h
        exact h }, fun a z hz => ?_⟩⟩
    · refine ⟨{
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
    · -- the derivative of an interpolant is at most its amplitude on the whole strip
      have inside : (s : ℂ) * z ∈ interpolationStrip Q.width := dilated_mem_early sPositive hz
      change ‖deriv (fun w => (D.sel a).test.value ((s : ℂ) * w)) z‖ ≤
        s * (S.constant * μ.value (s * (point a).re))
      rw [deriv_comp_mul_left (s : ℂ) (D.sel a).test.value z, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg sPositive.le]
      refine mul_le_mul_of_nonneg_left ?_ sPositive.le
      have hdiff : DifferentiableAt ℂ (D.sel a).test.value ((s : ℂ) * z) :=
        ((D.sel a).test.holomorphic _ (by rw [(D.sel a).domain]; exact inside)).differentiableAt
      rw [deriv_pi fun j => differentiableAt_pi.mp hdiff j]
      have bound0 : 0 ≤ S.constant * μ.value (s * (point a).re) :=
        mul_nonneg S.constant_positive.le (μ.nonnegative _)
      refine (pi_norm_le_iff_of_nonneg bound0).mpr fun j => ?_
      exact ((D.sel a).derivative_bound 1 one_pos (Nat.le_add_left 1 _) j _ inside).trans
        (mul_le_mul_of_nonneg_left (amplitudeμ a) S.constant_positive.le)

/-- Bounded real jets with values in the smaller part of an ordinary room and a complex target within a fixed multiple of
the Taylor error are attained by strip tests with values in the larger part, at all sufficiently small heights. The width of
the strips is at most one and equals the step back to the start. Every real affine equation of the jets and the target holds
for all values. Source: `04-calculus.tex:46–57,695–786`. -/
theorem exists_targetStrips_room (c : Space r) (room : OrdinaryRoom r c) :
    ∀ (J : ℕ) (M E : ℝ), 0 < M → 0 ≤ E → ∃ back least : ℝ, 0 < back ∧ back ≤ 1 ∧ 0 < least ∧
      ∀ (κ : Type) (shift : κ → ℝ), (∀ a, 0 ≤ shift a) → ∀ (point : κ → ℂ) (v : κ → ℕ → Space r) (target : κ → ComplexSpace r),
        (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) → (∀ a, Blueprint.complexify (v a 0) ∈ room.smaller) →
        (∀ a e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ M) →
        (∀ a, ‖target a - (fun j => ∑ l ∈ Finset.range (J + 2 + 1),
          (Complex.I * ((point a).im : ℂ)) ^ l / (l.factorial : ℂ) * (v a l j : ℂ))‖ ≤
            E * |(point a).im| ^ (J + 3)) →
        ∃ O : StripTests r c κ, O.width = back ∧
          (∀ a, MapsTo (O.value a) (interpolationStrip O.width) room.larger) ∧
          (∀ a, point a ∈ interpolationStrip O.width ∧ O.value a (point a) = target a) ∧
          (∀ a e, e ≤ J → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re = (v a e j : ℂ)) ∧
          (∀ a, O.start a = (point a).re - back - shift a) ∧
          (∀ a (w : Space r), interpolationRealForm w (v a 0) = interpolationRealForm w c →
            (∀ e, 0 < e → e ≤ J + 2 → interpolationRealForm w (v a e) = 0) →
            interpolationComplexForm w (target a) = (interpolationRealForm w c : ℂ) →
            ∀ z, interpolationComplexForm w (O.value a z) = (interpolationRealForm w c : ℂ)) ∧
          ∀ centre : κ → ℝ, ShiftReach (fun a => (point a).re) shift centre →
            (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - centre a| ≤ L →
            |(point a).im| ≤ modulus.value (point a).re ∧
              ∀ e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ modulus.value (point a).re) → O.SlowAbout centre O.start := by
  intro J M E positive nonneg
  obtain ⟨back, least, backPos, backLe, leastPos, make⟩ := exists_targetStrips_room_after c room J M E positive nonneg
  refine ⟨back, least, backPos, backLe, leastPos, fun κ shift shiftNonneg point v target nonreal low near bounded error => ?_⟩
  obtain ⟨O, width, range, hits, jets, start, affine, slow, -⟩ :=
    make κ shift shiftNonneg point v target nonreal low near bounded error
  exact ⟨O, width, range, hits, jets, start, affine, slow⟩

/-- Bounded real jets with values near the ordinary point and a complex target within a fixed multiple of
the Taylor error are attained by strip tests, at all sufficiently small heights. The box and the
neighbourhood depend on the given room only; the width of the strips is at most one and equals the step back to the
start. Every real affine equation of the jets and the target holds for all values.
Source: `04-calculus.tex:46–57,695–786`. -/
theorem exists_targetStrips_early (c : Space r) {near : Set (ComplexSpace r)} (opened : IsOpen near)
    (inside : Blueprint.complexify c ∈ near) :
    ∃ (box : Set (ComplexSpace r)) (N : Set (Space r)), IsCompact box ∧ box ⊆ near ∧ IsOpen N ∧ c ∈ N ∧
      ∀ (J : ℕ) (M E : ℝ), 0 < M → 0 ≤ E → ∃ back least : ℝ, 0 < back ∧ back ≤ 1 ∧ 0 < least ∧
        ∀ (κ : Type) (shift : κ → ℝ), (∀ a, 0 ≤ shift a) → ∀ (point : κ → ℂ) (v : κ → ℕ → Space r) (target : κ → ComplexSpace r),
          (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) → (∀ a, v a 0 ∈ N) →
          (∀ a e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ M) →
          (∀ a, ‖target a - (fun j => ∑ l ∈ Finset.range (J + 2 + 1),
            (Complex.I * ((point a).im : ℂ)) ^ l / (l.factorial : ℂ) * (v a l j : ℂ))‖ ≤
              E * |(point a).im| ^ (J + 3)) →
          ∃ O : StripTests r c κ, O.width = back ∧
            (∀ a, MapsTo (O.value a) (interpolationStrip O.width) box) ∧
            (∀ a, point a ∈ interpolationStrip O.width ∧ O.value a (point a) = target a) ∧
            (∀ a e, e ≤ J → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re = (v a e j : ℂ)) ∧
            (∀ a, O.start a = (point a).re - back - shift a) ∧
            (∀ a (w : Space r), interpolationRealForm w (v a 0) = interpolationRealForm w c →
              (∀ e, 0 < e → e ≤ J + 2 → interpolationRealForm w (v a e) = 0) →
              interpolationComplexForm w (target a) = (interpolationRealForm w c : ℂ) →
              ∀ z, interpolationComplexForm w (O.value a z) = (interpolationRealForm w c : ℂ)) ∧
            ∀ centre : κ → ℝ, ShiftReach (fun a => (point a).re) shift centre →
            (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - centre a| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ J + 2 → ‖v a e‖ ≤ modulus.value (point a).re) → O.SlowAbout centre O.start := by
  obtain ⟨R, large, fit⟩ := Metric.isOpen_iff.mp opened _ inside
  have small : 0 < R / 3 := by linarith
  have boxed : closure (concentricRoom c small).larger ⊆ closedBall (Blueprint.complexify c) (2 * (R / 3)) :=
    closure_ball_subset_closedBall
  have continuous : Continuous (Blueprint.complexify : Space r → ComplexSpace r) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  refine ⟨closure (concentricRoom c small).larger, Blueprint.complexify ⁻¹' ball (Blueprint.complexify c) (R / 3),
    (concentricRoom c small).larger_compact_closure,
    boxed.trans ((closedBall_subset_ball (by linarith)).trans fit), isOpen_ball.preimage continuous,
    mem_ball_self small, fun J M E positive nonneg => ?_⟩
  obtain ⟨back, least, backPos, backLe, leastPos, make⟩ :=
    exists_targetStrips_room c (concentricRoom c small) J M E positive nonneg
  refine ⟨back, least, backPos, backLe, leastPos, fun κ shift shiftNonneg point v target nonreal low near bounded error => ?_⟩
  obtain ⟨O, width, range, rest⟩ := make κ shift shiftNonneg point v target nonreal low near bounded error
  exact ⟨O, width, fun a z hz => subset_closure (range a hz), rest⟩

#print axioms interpolantStrips_slow_early
#print axioms StripTests.earlier
#print axioms StripTests.earlierBy
#print axioms ShiftReach.scale
#print axioms ShiftReach.of_half
#print axioms exists_targetStrips_room_after
#print axioms exists_targetStrips_room
#print axioms exists_targetStrips_early

end Hilbert16.CleanRoom
