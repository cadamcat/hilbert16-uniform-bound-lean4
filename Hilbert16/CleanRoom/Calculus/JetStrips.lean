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
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Strip tests with given bounded jets

Bounded finite jets at given real times are attained by strip tests in one compact box. The jets need
not be small: a dilation of the time makes them small, and the width of the common strip pays for it.
The positive jets of the tests are small on every window about given centres on which the given jets are, and they are
at most one modulus after every start when the given jets are at most one modulus at all the given times.
Source: `04-calculus.tex:46–57,660–664,695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology ContDiff

variable {r : ℕ} {c : Space r} {κ : Type}

/-- Jets under a dilation of the time. -/
theorem realJet_dilate {f : ℝ → ℂ} (smooth : ContDiff ℝ ∞ f) (s : ℝ) (e : ℕ) (u : ℝ) :
    realJet e (fun v => f (s * v)) u = (s : ℂ) ^ e * realJet e f (s * u) := by
  have h := congrFun (iteratedDeriv_comp_const_smul (n := e) (smooth.of_le (by exact_mod_cast le_top)) s) u
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  rw [h, ← Complex.ofReal_pow, Complex.real_smul]

private theorem dilate_mem {w s : ℝ} (positive : 0 < s) {z : ℂ} (inside : z ∈ interpolationStrip (w / s)) :
    (s : ℂ) * z ∈ interpolationStrip w := by
  change |((s : ℂ) * z).im| < w
  have h : |z.im| < w / s := inside
  rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos positive]
  rwa [lt_div_iff₀' positive] at h

/-- Strip tests read at a dilated time. Source: `04-calculus.tex:46–57`. -/
def StripTests.dilate (O : StripTests r c κ) {s : ℝ} (positive : 0 < s) : StripTests r c κ where
  width := O.width / s
  width_positive := div_pos O.width_positive positive
  value i z := O.value i ((s : ℂ) * z)
  reference i u := O.reference i (s * u)
  start i := O.start i / s
  test N i := {
    domain := interpolationStrip (O.width / s)
    domain_open := by
      have h : Continuous fun z : ℂ => |z.im| := by fun_prop
      exact isOpen_lt h continuous_const
    value := fun z => O.value i ((s : ℂ) * z)
    holomorphic := fun z hz => (O.holomorphic i _ (dilate_mem positive hz)).comp
      (analyticAt_const.mul analyticAt_id)
    real_symmetric := fun z hz hz' => by
      have old := (O.test N i).real_symmetric ((s : ℂ) * z)
      rw [O.test_value, O.test_domain] at old
      have flip : star ((s : ℂ) * z) = (s : ℂ) * star z := by
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      rw [← flip]
      exact old (dilate_mem positive hz) (flip ▸ dilate_mem positive hz')
    start := O.start i / s
    halfWidth := O.width / s
    halfWidth_positive := div_pos O.width_positive positive
    forward_domain := fun _ _ h => h
    real_reference := fun u => O.reference i (s * u)
    real_agreement := fun u _ => by
      have h := O.real_value i (s * u)
      rwa [Complex.ofReal_mul] at h
    return_to_germ := by
      have limit := (O.test N i).return_to_germ
      rw [O.test_value] at limit
      have h := limit.comp (tendsto_id.const_mul_atTop positive)
      refine h.congr fun u => ?_
      simp only [Function.comp_apply, id_eq, Complex.ofReal_mul]
    slow_jets := fun j a low high => by
      have old := (O.test N i).slow_jets j a low high
      rw [O.test_reference] at old
      have h := ((old.comp (tendsto_id.const_mul_atTop positive)).const_mul ((s : ℂ) ^ a))
      rw [mul_zero] at h
      exact h.congr fun u => (realJet_dilate (O.reference_smooth i j) s a u).symm }
  test_value _ _ := rfl
  test_reference _ _ := rfl
  test_start _ _ := rfl
  test_domain _ _ := rfl
  test_width _ _ := rfl
  bound := max 1 s * O.bound
  bound_positive := mul_pos (lt_max_of_lt_left one_pos) O.bound_positive
  value_bound i z hz := (O.value_bound i _ (dilate_mem positive hz)).trans
    (le_mul_of_one_le_left O.bound_positive.le (le_max_left _ _))
  slope_bound i z hz := by
    have inner : HasDerivAt (fun w : ℂ => (s : ℂ) * w) (s : ℂ) z := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id z).const_mul (s : ℂ)
    have outer := (O.holomorphic i _ (dilate_mem positive hz)).differentiableAt.hasDerivAt
    have h := outer.scomp z inner
    change ‖deriv (O.value i ∘ fun w : ℂ => (s : ℂ) * w) z‖ ≤ _
    rw [h.deriv, norm_smul, Complex.norm_real, Real.norm_of_nonneg positive.le]
    exact mul_le_mul (le_max_right _ _) (O.slope_bound i _ (dilate_mem positive hz)) (norm_nonneg _)
      (zero_le_one.trans (le_max_left _ _))
  jetBound a := s ^ a * O.jetBound a
  jet_bound i j a u := by
    rw [realJet_dilate (O.reference_smooth i j), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg positive.le]
    exact mul_le_mul_of_nonneg_left (O.jet_bound i j a _) (pow_nonneg positive.le _)

/-- Slowness about dilated centres. -/
theorem StripTests.SlowAbout.dilate {O : StripTests r c κ} {centre start : κ → ℝ} {s : ℝ} (positive : 0 < s)
    (h : O.SlowAbout (fun i => s * centre i) start) :
    (O.dilate positive).SlowAbout centre (fun i => start i / s) := by
  intro L a low
  obtain ⟨small, bound⟩ := h (s * L) a low
  refine ⟨{
    value := fun u => s ^ a * small.value (s * u)
    nonnegative := fun u => mul_nonneg (pow_nonneg positive.le _) (small.nonnegative _)
    tends_zero := by
      have h := (small.tends_zero.comp (tendsto_id.const_mul_atTop positive)).const_mul (s ^ a)
      rw [mul_zero] at h
      exact h }, fun i j u past near => ?_⟩
  change ‖realJet a (fun v => (O.reference i (s * v) j : ℂ)) u‖ ≤ s ^ a * small.value (s * u)
  rw [realJet_dilate (O.reference_smooth i j), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg positive.le]
  refine mul_le_mul_of_nonneg_left (bound i j (s * u) ?_ ?_) (pow_nonneg positive.le _)
  · rwa [div_le_iff₀' positive] at past
  · rw [← mul_sub, abs_mul, abs_of_pos positive]
    exact mul_le_mul_of_nonneg_left near positive.le

/-- Strip tests with prescribed real jets through the real points of `N`, with values in `box`, for every order and
every bound of the jets. With the positive jets at most one modulus at all times, the tests are slow after every start.
Source: `04-calculus.tex:46–57,660–664,695–786`. -/
def JetStripsIn (c : Space r) (box : Set (ComplexSpace r)) (N : Set (Space r)) : Prop :=
      ∀ (J : ℕ) (M : ℝ), 0 < M → ∃ back : ℝ, 0 < back ∧
        ∀ (κ : Type) (time : κ → ℝ) (v : κ → ℕ → Space r), (∀ a, v a 0 ∈ N) →
          (∀ a e, 0 < e → e ≤ J → ‖v a e‖ ≤ M) → ∃ O : StripTests r c κ,
            (∀ a, MapsTo (O.value a) (interpolationStrip O.width) box) ∧
            (∀ a e, e ≤ J → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (time a) = (v a e j : ℂ)) ∧
            (∀ a, O.start a = time a - back) ∧
            (∀ centre : κ → ℝ, (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |time a - centre a| ≤ L →
              ∀ e, 0 < e → e ≤ J → ‖v a e‖ ≤ modulus.value (time a)) → O.SlowAbout centre O.start) ∧
            ((∃ modulus : VanishingModulus, ∀ a e, 0 < e → e ≤ J → ‖v a e‖ ≤ modulus.value (time a)) →
              ∀ start : κ → ℝ, O.SlowAfter start)

/-- Bounded real jets with values near the ordinary point are attained by strip tests at given times. The
box, the neighbourhood and the step before the times depend on the order and the bound only.
Source: `04-calculus.tex:46–57,695–786`. -/
theorem exists_jetStrips (c : Space r) {near : Set (ComplexSpace r)} (opened : IsOpen near)
    (inside : Blueprint.complexify c ∈ near) :
    ∃ (box : Set (ComplexSpace r)) (N : Set (Space r)), IsCompact box ∧ box ⊆ near ∧ IsOpen N ∧ c ∈ N ∧
      JetStripsIn c box N := by
  obtain ⟨R, large, fit⟩ := Metric.isOpen_iff.mp opened _ inside
  have small : 0 < R / 3 := by linarith
  have boxed : closure (concentricRoom c small).larger ⊆ closedBall (Blueprint.complexify c) (2 * (R / 3)) :=
    closure_ball_subset_closedBall
  have continuous : Continuous (Blueprint.complexify : Space r → ComplexSpace r) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  refine ⟨closure (concentricRoom c small).larger, Blueprint.complexify ⁻¹' ball (Blueprint.complexify c) (R / 3),
    (concentricRoom c small).larger_compact_closure,
    boxed.trans ((closedBall_subset_ball (by linarith)).trans fit), isOpen_ball.preimage continuous,
    mem_ball_self small, fun J M positive => ?_⟩
  let Q : OrdinaryInterpolationRequest r c := {
    room := concentricRoom c small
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
    targetError := 0
    targetError_nonnegative := le_rfl }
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
  refine ⟨1 / s, by positivity, fun κ time v near bounded => ?_⟩
  let e₀ (a : κ) : ℝ := min 1 (Real.exp (-time a))
  have ePositive (a : κ) : 0 < e₀ a := lt_min one_pos (Real.exp_pos _)
  have eOne (a : κ) : e₀ a ≤ 1 := min_le_left _ _
  let height (a : κ) : ℝ := S.radius / 4 * e₀ a
  have heightPositive (a : κ) : 0 < height a := by have := ePositive a; dsimp only [height]; positivity
  let step : ℝ := min S.scale (S.radius / (4 * (R / 3)))
  have stepPositive : 0 < step := lt_min S.scale_positive (by positivity)
  let jet (a : κ) (l : ℕ) : Space r := if l ≤ J then (s ^ l)⁻¹ • v a l else 0
  have jetZero (a : κ) : jet a 0 = v a 0 := by simp [jet]
  let datum (a : κ) : OrdinaryInterpolationDatum Q := {
    anchor := s * time a
    height := height a
    height_ne := (heightPositive a).ne'
    jet := jet a
    value_room := by
      rw [jetZero]
      exact near a
    target := fun j => ∑ l ∈ Finset.range (Q.matchOrder + 1),
      (Complex.I * (height a : ℂ)) ^ l / (l.factorial : ℂ) * (jet a l j : ℂ)
    target_error := by
      rw [sub_self, norm_zero]
      exact mul_nonneg le_rfl (by positivity) }
  have offset (a : κ) : ‖v a 0 - c‖ ≤ R / 3 := by
    refine (pi_norm_le_iff_of_nonneg small.le).mpr fun j => ?_
    have h := (norm_le_pi_norm (Blueprint.complexify (v a 0) - Blueprint.complexify c) j).trans
      (mem_ball_iff_norm.mp (near a)).le
    have read : (Blueprint.complexify (v a 0) - Blueprint.complexify c) j = ((v a 0 j - c j : ℝ) : ℂ) := by
      simp [Blueprint.complexify]
    rwa [read, Complex.norm_real] at h
  -- the amplitude of a datum with positive jets at most `δ`
  have amplitude (a : κ) {δ : ℝ} (nonneg : 0 ≤ δ) (jets : ∀ e, 0 < e → e ≤ J → ‖v a e‖ ≤ δ) :
      interpolationAmplitude (datum a) (step * e₀ a) ≤ S.radius / 2 * e₀ a + (J + 3) * (δ / s) := by
    have each (l : ℕ) : (if l = 0 then 0 else ‖jet a l‖) ≤ δ / s := by
      have positiveRatio : 0 ≤ δ / s := by positivity
      by_cases zero : l = 0
      · rwa [if_pos zero]
      · rw [if_neg zero]
        by_cases low : l ≤ J
        · simp only [jet, if_pos low, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg sPositive.le]
          rw [inv_mul_eq_div]
          refine div_le_div₀ nonneg (jets l (Nat.pos_of_ne_zero zero) low) sPositive ?_
          exact le_self_pow₀ sOne zero
        · simpa only [jet, if_neg low, norm_zero] using positiveRatio
    have sizes : interpolationJetSize (datum a) ≤ (J + 3) * (δ / s) := by
      change ∑ l ∈ Finset.range (J + 2 + 1), (if l = 0 then 0 else ‖jet a l‖) ≤ _
      refine (Finset.sum_le_sum fun l _ => each l).trans (le_of_eq ?_)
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
    have power : |height a| ^ (J + 3 - J - 2) = height a := by
      rw [show J + 3 - J - 2 = 1 by omega, pow_one, abs_of_pos (heightPositive a)]
    unfold interpolationAmplitude
    change step * e₀ a * ‖jet a 0 - c‖ + interpolationJetSize (datum a) +
      (1 + (0 : ℝ)) * |height a| ^ (J + 3 - J - 2) ≤ _
    rw [power]
    have : height a = S.radius / 4 * e₀ a := rfl
    linarith
  have halfOne (a : κ) : S.radius / 2 * e₀ a ≤ S.radius / 2 := by
    have := mul_le_mul_of_nonneg_left (eOne a) (show 0 ≤ S.radius / 2 by positivity)
    linarith
  let D : TrialData S κ := {
    datum := datum
    bumpScale := fun a => step * e₀ a
    bump_positive := fun a => mul_pos stepPositive (ePositive a)
    bump_le := fun a => (mul_le_of_le_one_right stepPositive.le (eOne a)).trans (min_le_left _ _)
    height_small := fun a => by
      change |height a| < S.radius
      rw [abs_of_pos (heightPositive a)]
      have := halfOne a
      dsimp only [height]
      linarith [mul_pos radius (ePositive a)]
    amplitude_small := fun a => by
      have := amplitude a positive.le (bounded a)
      linarith [halfOne a] }
  let I := interpolantStrips D
  refine ⟨I.dilate sPositive, fun a z hz => interpolantStrips_range D a (dilate_mem sPositive hz),
    fun a e low j => ?_, fun a => ?_, fun centre windows => ?_, ?_⟩
  · have value := interpolantStrips_jets D a e low j
    change realJet e (fun t => (I.reference a (s * t) j : ℂ)) (time a) = _
    change realJet e (fun t => (I.reference a t j : ℂ)) (s * time a) = ((jet a e j : ℝ) : ℂ) at value
    rw [realJet_dilate (I.reference_smooth a j), value]
    simp only [jet, if_pos low, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow]
    have nonzero : (s : ℂ) ^ e ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr sPositive.ne')
    field_simp
  · change (s * time a - 1) / s = time a - 1 / s
    field_simp
  · refine StripTests.SlowAbout.dilate (start := I.start) sPositive ?_
    refine interpolantStrips_slow D _ fun L => ?_
    obtain ⟨modulus, window⟩ := windows L
    refine ⟨{
      value := fun w => S.radius / 2 * Real.exp (-(w / s)) + (J + 3) * (modulus.value (w / s) / s)
      nonnegative := fun w => by
        have := modulus.nonnegative (w / s)
        positivity
      tends_zero := by
        have scaled : Tendsto (fun w : ℝ => w / s) atTop atTop := tendsto_id.atTop_div_const sPositive
        have first := (Real.tendsto_exp_neg_atTop_nhds_zero.comp scaled).const_mul (S.radius / 2)
        have second := ((modulus.tends_zero.comp scaled).div_const s).const_mul ((J : ℝ) + 3)
        have total := first.add second
        rw [mul_zero, zero_div, mul_zero, add_zero] at total
        exact total }, fun a close => ?_⟩
    have closer : |time a - centre a| ≤ L := by
      have h : |s * time a - s * centre a| ≤ L := close
      rw [← mul_sub, abs_mul, abs_of_pos sPositive] at h
      exact (le_mul_of_one_le_left (abs_nonneg _) sOne).trans h
    have h := amplitude a (modulus.nonnegative (time a)) (window a closer)
    have back : s * time a / s = time a := by field_simp
    change interpolationAmplitude (datum a) (step * e₀ a) ≤
      S.radius / 2 * Real.exp (-(s * time a / s)) + (J + 3) * (modulus.value (s * time a / s) / s)
    rw [back]
    have cap : S.radius / 2 * e₀ a ≤ S.radius / 2 * Real.exp (-time a) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    linarith
  · -- with one modulus at all times, the jets are at most one modulus at every time
    rintro ⟨modulus, bound⟩ start
    let μ : VanishingModulus := {
      value := fun w => S.radius / 2 * Real.exp (-(w / s)) + (J + 3) * (modulus.value (w / s) / s)
      nonnegative := fun w => by
        have := modulus.nonnegative (w / s)
        positivity
      tends_zero := by
        have scaled : Tendsto (fun w : ℝ => w / s) atTop atTop := tendsto_id.atTop_div_const sPositive
        have first := (Real.tendsto_exp_neg_atTop_nhds_zero.comp scaled).const_mul (S.radius / 2)
        have second := ((modulus.tends_zero.comp scaled).div_const s).const_mul ((J : ℝ) + 3)
        have total := first.add second
        rw [mul_zero, zero_div, mul_zero, add_zero] at total
        exact total }
    obtain ⟨moduli, paid⟩ := exists_interpolantJetModuli S μ
    have amplitudeμ (a : κ) : D.amplitude a ≤ μ.value (D.datum a).anchor := by
      have h := amplitude a (modulus.nonnegative (time a)) (bound a)
      have back : s * time a / s = time a := by field_simp
      change interpolationAmplitude (datum a) (step * e₀ a) ≤
        S.radius / 2 * Real.exp (-(s * time a / s)) + (J + 3) * (modulus.value (s * time a / s) / s)
      rw [back]
      have cap : S.radius / 2 * e₀ a ≤ S.radius / 2 * Real.exp (-time a) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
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

#print axioms StripTests.dilate
#print axioms exists_jetStrips

end Hilbert16.CleanRoom
