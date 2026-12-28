import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.BoxNormalizationBasic
/-! # Multiplying a terminal factor by a bounded parameter function -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint

/- Proof sketch. Put the multiplier in one new ordinary argument in front:
`ordinary' p = Fin.cons (s p) (f.ordinary p)` with `s p = ρ * (r p - L / 2) / L`
(`ρ = f.radius`), center `c'` with `c' 0 = 0` and `c' (j + 1) = f.center j`
(indices of `Fin (k + 1 + n + 1)` by value), same radius, and the field with
domain `{w | ‖w 0‖ < 3ρ ∧ (fun j => w (j + 1)) ∈ f.field.domain}` and value
`(L / 2 + (L / ρ) * w 0) * f.field.value (fun j => w (j + 1))`; bound
`(L / 2 + 3 L + 1) * f.field.bound`. Open: preimages under continuous maps.
Analytic: product of an affine coordinate and a composition with a continuous
linear map. Bounded: `‖L/2 + (L/ρ) w 0‖ ≤ L/2 + 3L`. Real values: product of a
real number and a value with zero imaginary part. Larger room: the sup-norm
ball of radius `2ρ` around `c'` has front coordinate `< 2ρ` and its other
coordinates in `ball f.center (2ρ)`. The arguments of `f'` are `s p` in front
of those of `f` (`Fin.append`/`Fin.cons` index computation), so
`f'.value = (L/2 + (L/ρ) s p) * f.value = r p * f.value` (real part of a real
multiple), and `|s p| ≤ ρ / 2 < ρ` when `0 ≤ r p ≤ L`. -/

@[reducible] private def rescaledFrontIdx (k n : ℕ) : Fin ((k + 1) + n + 1) := ⟨0, by omega⟩

@[reducible] private def rescaledRestIdx (k n : ℕ) (j : Fin (k + n + 1)) : Fin ((k + 1) + n + 1) :=
  ⟨j.val + 1, by omega⟩

private lemma rescaled_idx_cases (k n : ℕ) (i : Fin ((k + 1) + n + 1)) :
    i = rescaledFrontIdx k n ∨ ∃ j : Fin (k + n + 1), i = rescaledRestIdx k n j := by
  rcases i with ⟨v, hv⟩
  cases v with
  | zero =>
    left
    ext
    rfl
  | succ v =>
    right
    refine ⟨⟨v, by omega⟩, ?_⟩
    ext
    rfl

@[reducible] private def rescaledCenter (k n : ℕ) (c : ComplexSpace (k + n + 1)) :
    ComplexSpace ((k + 1) + n + 1) := fun i =>
  if h : i.val = 0 then 0
  else c ⟨i.val - 1, by omega⟩

private lemma rescaledCenter_front (k n : ℕ) (c : ComplexSpace (k + n + 1)) :
    rescaledCenter k n c (rescaledFrontIdx k n) = 0 := by
  dsimp [rescaledCenter, rescaledFrontIdx]

private lemma rescaledCenter_rest (k n : ℕ) (c : ComplexSpace (k + n + 1)) (j : Fin (k + n + 1)) :
    rescaledCenter k n c (rescaledRestIdx k n j) = c j := by
  dsimp [rescaledCenter, rescaledRestIdx]

private def rescaledFrontCLM (k n : ℕ) :
    ComplexSpace ((k + 1) + n + 1) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (rescaledFrontIdx k n)

private def rescaledRestCLM (k n : ℕ) :
    ComplexSpace ((k + 1) + n + 1) →L[ℂ] ComplexSpace (k + n + 1) :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (R := ℂ) (rescaledRestIdx k n j))

private lemma rescaled_domain_open (k n : ℕ) (ρ : ℝ) (dom : Set (ComplexSpace (k + n + 1)))
    (hdom : IsOpen dom) :
    IsOpen {w : ComplexSpace ((k + 1) + n + 1) |
      ‖rescaledFrontCLM k n w‖ < 3 * ρ ∧ rescaledRestCLM k n w ∈ dom} := by
  have h1 : IsOpen (rescaledFrontCLM k n ⁻¹' Metric.ball (0 : ℂ) (3 * ρ)) :=
    Metric.isOpen_ball.preimage (rescaledFrontCLM k n).continuous
  have h2 : IsOpen (rescaledRestCLM k n ⁻¹' dom) :=
    hdom.preimage (rescaledRestCLM k n).continuous
  have heq : {w : ComplexSpace ((k + 1) + n + 1) |
      ‖rescaledFrontCLM k n w‖ < 3 * ρ ∧ rescaledRestCLM k n w ∈ dom} =
      (rescaledFrontCLM k n ⁻¹' Metric.ball (0 : ℂ) (3 * ρ)) ∩ (rescaledRestCLM k n ⁻¹' dom) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rfl
  rw [heq]
  exact h1.inter h2

private lemma rescaled_value_analytic (k n : ℕ) (L ρ : ℝ) (field : BoundedAnalyticField (k + n + 1))
    (w : ComplexSpace ((k + 1) + n + 1))
    (hw : rescaledRestCLM k n w ∈ field.domain) :
    AnalyticAt ℂ (fun v =>
      (((L / 2 : ℝ) : ℂ) + ((L / ρ : ℝ) : ℂ) * rescaledFrontCLM k n v) *
        field.value (rescaledRestCLM k n v)) w := by
  have hg1 : AnalyticAt ℂ (fun v =>
      ((L / 2 : ℝ) : ℂ) + ((L / ρ : ℝ) : ℂ) * rescaledFrontCLM k n v) w := by
    apply AnalyticAt.add analyticAt_const
    apply AnalyticAt.mul analyticAt_const
    exact (rescaledFrontCLM k n).analyticAt w
  have hg2 : AnalyticAt ℂ (fun v => field.value (rescaledRestCLM k n v)) w := by
    exact (field.analytic _ hw).comp ((rescaledRestCLM k n).analyticAt w)
  exact hg1.mul hg2

private lemma rescaled_mem_ball_iff (k n : ℕ) (c : ComplexSpace (k + n + 1)) (R : ℝ) (hR : 0 < R)
    (w : ComplexSpace ((k + 1) + n + 1)) :
    w ∈ Metric.ball (rescaledCenter k n c) R ↔
      ‖rescaledFrontCLM k n w‖ < R ∧ rescaledRestCLM k n w ∈ Metric.ball c R := by
  rw [Metric.mem_ball, Metric.mem_ball, dist_pi_lt_iff hR, dist_pi_lt_iff hR]
  constructor
  · intro h
    have hfront : dist (w (rescaledFrontIdx k n)) (rescaledCenter k n c (rescaledFrontIdx k n)) < R :=
      h (rescaledFrontIdx k n)
    rw [rescaledCenter_front, dist_zero_right] at hfront
    refine ⟨hfront, fun j => ?_⟩
    have hj : dist (w (rescaledRestIdx k n j)) (rescaledCenter k n c (rescaledRestIdx k n j)) < R :=
      h (rescaledRestIdx k n j)
    rw [rescaledCenter_rest] at hj
    exact hj
  · rintro ⟨hfront, hrest⟩ i
    rcases rescaled_idx_cases k n i with rfl | ⟨j, rfl⟩
    · rw [rescaledCenter_front, dist_zero_right]
      exact hfront
    · rw [rescaledCenter_rest]
      exact hrest j

private def rescaledField {a n : ℕ} (f : ScalarFactor a n) (L : ℝ) (hL : 0 < L) :
    BoundedAnalyticField ((f.ordinaryCount + 1) + n + 1) where
  domain := {w | ‖rescaledFrontCLM f.ordinaryCount n w‖ < 3 * f.radius ∧
    rescaledRestCLM f.ordinaryCount n w ∈ f.field.domain}
  domain_open := rescaled_domain_open f.ordinaryCount n f.radius f.field.domain f.field.domain_open
  value := fun w =>
    (((L / 2 : ℝ) : ℂ) + ((L / f.radius : ℝ) : ℂ) * rescaledFrontCLM f.ordinaryCount n w) *
      f.field.value (rescaledRestCLM f.ordinaryCount n w)
  analytic := fun w hw => rescaled_value_analytic f.ordinaryCount n L f.radius f.field w hw.2
  bound := (4 * L + 1) * f.field.bound
  bound_positive := by
    have : 0 < 4 * L + 1 := by linarith
    exact mul_pos this f.field.bound_positive
  bounded := by
    intro w hw
    have h1 : ‖rescaledFrontCLM f.ordinaryCount n w‖ < 3 * f.radius := hw.1
    have h2 : rescaledRestCLM f.ordinaryCount n w ∈ f.field.domain := hw.2
    have hbound2 : ‖f.field.value (rescaledRestCLM f.ordinaryCount n w)‖ ≤ f.field.bound :=
      f.field.bounded _ h2
    have hfactor : ‖((L / 2 : ℝ) : ℂ) + ((L / f.radius : ℝ) : ℂ) * rescaledFrontCLM f.ordinaryCount n w‖ ≤ 4 * L + 1 := by
      have hnorm_add := norm_add_le (((L / 2 : ℝ) : ℂ)) (((L / f.radius : ℝ) : ℂ) * rescaledFrontCLM f.ordinaryCount n w)
      have hnorm_mul : ‖((L / f.radius : ℝ) : ℂ) * rescaledFrontCLM f.ordinaryCount n w‖ =
          (L / f.radius) * ‖rescaledFrontCLM f.ordinaryCount n w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hL f.radius_positive).le]
      have hnorm_L2 : ‖((L / 2 : ℝ) : ℂ)‖ = L / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [hnorm_L2, hnorm_mul] at hnorm_add
      have hstep : L / 2 + (L / f.radius) * ‖rescaledFrontCLM f.ordinaryCount n w‖ ≤ 4 * L + 1 := by
        have hrf : f.radius ≠ 0 := f.radius_positive.ne'
        have hmul : (L / f.radius) * ‖rescaledFrontCLM f.ordinaryCount n w‖ ≤ (L / f.radius) * (3 * f.radius) :=
          mul_le_mul_of_nonneg_left h1.le (div_pos hL f.radius_positive).le
        have hcalc : (L / f.radius) * (3 * f.radius) = 3 * L := by
          calc (L / f.radius) * (3 * f.radius) = (L / f.radius * f.radius) * 3 := by ring
          _ = L * 3 := by rw [div_mul_cancel₀ _ hrf]
          _ = 3 * L := by ring
        linarith
      exact hnorm_add.trans hstep
    rw [norm_mul]
    have hpos : 0 ≤ f.field.bound := f.field.bound_positive.le
    have hfpos : 0 ≤ ‖((L / 2 : ℝ) : ℂ) + ((L / f.radius : ℝ) : ℂ) * rescaledFrontCLM f.ordinaryCount n w‖ := norm_nonneg _
    nlinarith
  real_values := by
    intro x hx
    have hfront_im : (rescaledFrontCLM f.ordinaryCount n (complexify x)).im = 0 := rfl
    have hfactor_im : (((L / 2 : ℝ) : ℂ) + ((L / f.radius : ℝ) : ℂ) * rescaledFrontCLM f.ordinaryCount n (complexify x)).im = 0 := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        hfront_im, mul_zero, zero_mul, add_zero]
    have hrest_eq : rescaledRestCLM f.ordinaryCount n (complexify x) =
        complexify (fun j => x (rescaledRestIdx f.ordinaryCount n j)) := by
      ext j
      rfl
    have hrest_mem : complexify (fun j => x (rescaledRestIdx f.ordinaryCount n j)) ∈ f.field.domain := by
      rw [← hrest_eq]
      exact hx.2
    have hval_im : (f.field.value (rescaledRestCLM f.ordinaryCount n (complexify x))).im = 0 := by
      rw [hrest_eq]
      exact f.field.real_values (fun j => x (rescaledRestIdx f.ordinaryCount n j)) hrest_mem
    change (((L / 2 : ℝ) : ℂ) + ((L / f.radius : ℝ) : ℂ) * rescaledFrontCLM f.ordinaryCount n (complexify x)).re *
        (f.field.value (rescaledRestCLM f.ordinaryCount n (complexify x))).im +
      (((L / 2 : ℝ) : ℂ) + ((L / f.radius : ℝ) : ℂ) * rescaledFrontCLM f.ordinaryCount n (complexify x)).im *
        (f.field.value (rescaledRestCLM f.ordinaryCount n (complexify x))).re = 0
    rw [hval_im, hfactor_im, mul_zero, zero_mul, add_zero]

private lemma rescaled_larger_room {a n : ℕ} (f : ScalarFactor a n) (L : ℝ) (hL : 0 < L) :
    Metric.ball (rescaledCenter f.ordinaryCount n f.center) (2 * f.radius) ⊆
      (rescaledField f L hL).domain := by
  intro w hw
  have hpos : 0 < 2 * f.radius := mul_pos two_pos f.radius_positive
  rw [rescaled_mem_ball_iff f.ordinaryCount n f.center (2 * f.radius) hpos] at hw
  refine ⟨?_, f.larger_room hw.2⟩
  linarith [f.radius_positive]

abbrev rescaledScalarFactor {a n : ℕ} (f : ScalarFactor a n) {L : ℝ} (hL : 0 < L)
    (r : Space a → ℝ) : ScalarFactor a n where
  ordinaryCount := f.ordinaryCount + 1
  ordinary := fun p => Fin.cons (f.radius * (r p - L / 2) / L) (f.ordinary p)
  center := rescaledCenter f.ordinaryCount n f.center
  radius := f.radius
  radius_positive := f.radius_positive
  field := rescaledField f L hL
  larger_room := rescaled_larger_room f L hL

private lemma rescaled_arguments_front {a n : ℕ} (f : ScalarFactor a n) {L : ℝ} (hL : 0 < L)
    (r : Space a → ℝ) (p : Space a) (X : Space n) (z : ℝ) :
    (rescaledScalarFactor f hL r).arguments p X z 0 =
      f.radius * (r p - L / 2) / L := by
  have hidx : (0 : Fin ((f.ordinaryCount + 1) + n + 1)) = Fin.castAdd 1 (Fin.castAdd n 0) := by
    ext
    rfl
  rw [hidx]
  dsimp [rescaledScalarFactor, ScalarFactor.arguments]
  rw [Fin.append_left, Fin.append_left, Fin.cons_zero]

private lemma rescaled_arguments_rest {a n : ℕ} (f : ScalarFactor a n) {L : ℝ} (hL : 0 < L)
    (r : Space a → ℝ) (p : Space a) (X : Space n) (z : ℝ) (j : Fin (f.ordinaryCount + n + 1)) :
    (rescaledScalarFactor f hL r).arguments p X z (rescaledRestIdx f.ordinaryCount n j) =
      f.arguments p X z j := by
  dsimp [rescaledScalarFactor, ScalarFactor.arguments]
  cases j using Fin.addCases with
  | left l =>
    cases l using Fin.addCases with
    | left ord =>
      have hidx : rescaledRestIdx f.ordinaryCount n (Fin.castAdd 1 (Fin.castAdd n ord)) =
          Fin.castAdd 1 (Fin.castAdd n (Fin.succ ord)) := by
        ext
        simp only [Fin.val_castAdd, Fin.val_succ]
      rw [hidx, Fin.append_left, Fin.append_left, Fin.cons_succ,
        Fin.append_left, Fin.append_left]
    | right prof =>
      have hidx : rescaledRestIdx f.ordinaryCount n (Fin.castAdd 1 (Fin.natAdd f.ordinaryCount prof)) =
          Fin.castAdd 1 (Fin.natAdd (f.ordinaryCount + 1) prof) := by
        ext
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega
      rw [hidx, Fin.append_left, Fin.append_right,
        Fin.append_left, Fin.append_right]
  | right r0 =>
    have hr0 : r0 = 0 := Subsingleton.elim _ _
    subst hr0
    have hidx : rescaledRestIdx f.ordinaryCount n (Fin.natAdd (f.ordinaryCount + n) 0) =
        Fin.natAdd ((f.ordinaryCount + 1) + n) 0 := by
      ext
      simp only [Fin.val_natAdd]
      omega
    rw [hidx, Fin.append_right, Fin.append_right]

private lemma rescaled_complexify_front {a n : ℕ} (f : ScalarFactor a n) {L : ℝ} (hL : 0 < L)
    (r : Space a → ℝ) (p : Space a) (X : Space n) (z : ℝ) :
    rescaledFrontCLM f.ordinaryCount n (complexify ((rescaledScalarFactor f hL r).arguments p X z)) =
      ((f.radius * (r p - L / 2) / L : ℝ) : ℂ) := by
  dsimp [rescaledFrontCLM, complexify]
  rw [rescaled_arguments_front]

private lemma rescaled_complexify_rest {a n : ℕ} (f : ScalarFactor a n) {L : ℝ} (hL : 0 < L)
    (r : Space a → ℝ) (p : Space a) (X : Space n) (z : ℝ) :
    rescaledRestCLM f.ordinaryCount n (complexify ((rescaledScalarFactor f hL r).arguments p X z)) =
      complexify (f.arguments p X z) := by
  ext j
  dsimp [rescaledRestCLM, complexify]
  rw [rescaled_arguments_rest]

private lemma rescaled_value_eq {a n : ℕ} (f : ScalarFactor a n) {L : ℝ} (hL : 0 < L)
    (r : Space a → ℝ) (p : Space a) (X : Space n) (z : ℝ) :
    (rescaledScalarFactor f hL r).value p X z = r p * f.value p X z := by
  have hw_front := rescaled_complexify_front f hL r p X z
  have hw_rest := rescaled_complexify_rest f hL r p X z
  have hreal_calc : L / 2 + (L / f.radius) * (f.radius * (r p - L / 2) / L) = r p := by
    have hrf : f.radius ≠ 0 := f.radius_positive.ne'
    have hLne : L ≠ 0 := hL.ne'
    calc
      L / 2 + (L / f.radius) * (f.radius * (r p - L / 2) / L) =
        L / 2 + (L / f.radius * f.radius) * ((r p - L / 2) / L) := by ring
      _ = L / 2 + L * ((r p - L / 2) / L) := by rw [div_mul_cancel₀ _ hrf]
      _ = L / 2 + (r p - L / 2) := by rw [mul_div_cancel₀ _ hLne]
      _ = r p := by ring
  have hcalc : ((L / 2 : ℝ) : ℂ) + ((L / f.radius : ℝ) : ℂ) * ((f.radius * (r p - L / 2) / L : ℝ) : ℂ) =
      ((r p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, hreal_calc]
  have hval_eq : (rescaledScalarFactor f hL r).field.value
      (complexify ((rescaledScalarFactor f hL r).arguments p X z)) =
      ((r p : ℝ) : ℂ) * f.field.value (complexify (f.arguments p X z)) := by
    have hdef : (rescaledScalarFactor f hL r).field.value
        (complexify ((rescaledScalarFactor f hL r).arguments p X z)) =
        (((L / 2 : ℝ) : ℂ) + ((L / f.radius : ℝ) : ℂ) *
          rescaledFrontCLM f.ordinaryCount n (complexify ((rescaledScalarFactor f hL r).arguments p X z))) *
          f.field.value (rescaledRestCLM f.ordinaryCount n (complexify ((rescaledScalarFactor f hL r).arguments p X z))) := rfl
    rw [hdef, hw_front, hw_rest, hcalc]
  change ((rescaledScalarFactor f hL r).field.value (complexify ((rescaledScalarFactor f hL r).arguments p X z))).re =
    r p * f.value p X z
  rw [hval_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

private lemma rescaled_ball_mem {a n : ℕ} (f : ScalarFactor a n) {L : ℝ} (hL : 0 < L)
    (r : Space a → ℝ) (p : Space a) (X : Space n) (z : ℝ)
    (hr0 : 0 ≤ r p) (hrL : r p ≤ L)
    (hmem : complexify (f.arguments p X z) ∈ Metric.ball f.center f.radius) :
    complexify ((rescaledScalarFactor f hL r).arguments p X z) ∈
      Metric.ball (rescaledScalarFactor f hL r).center (rescaledScalarFactor f hL r).radius := by
  have hiff := rescaled_mem_ball_iff f.ordinaryCount n f.center f.radius f.radius_positive
    (complexify ((rescaledScalarFactor f hL r).arguments p X z))
  rw [hiff]
  rw [rescaled_complexify_front, rescaled_complexify_rest]
  refine ⟨?_, hmem⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hrf : 0 < f.radius := f.radius_positive
  have habs : |f.radius * (r p - L / 2) / L| ≤ f.radius / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hrf, abs_of_pos hL]
    have hsub : |r p - L / 2| ≤ L / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have : f.radius * |r p - L / 2| ≤ f.radius * (L / 2) :=
      mul_le_mul_of_nonneg_left hsub hrf.le
    have : f.radius * |r p - L / 2| / L ≤ (f.radius * (L / 2)) / L :=
      div_le_div_of_nonneg_right this hL.le
    refine this.trans_eq ?_
    field_simp
  linarith

/-- A terminal factor times a parameter multiplier with values in `[0, L]`
is a terminal factor with one more ordinary argument, the same radius, and a
bound multiplied by `4L + 1`; the realized arguments stay in its ball.
Source: 09-subdivision.tex:69–76,365–401. -/
theorem exists_rescaled_factor {a n : ℕ} (f : ScalarFactor a n) {L : ℝ} (hL : 0 < L)
    (r : Space a → ℝ) :
    ∃ f' : ScalarFactor a n,
      f'.ordinaryCount = f.ordinaryCount + 1 ∧ f'.radius = f.radius ∧
      f'.field.bound ≤ (4 * L + 1) * f.field.bound ∧
      (∀ p X z, f'.value p X z = r p * f.value p X z) ∧
      ∀ p X z, 0 ≤ r p → r p ≤ L →
        complexify (f.arguments p X z) ∈ ball f.center f.radius →
        complexify (f'.arguments p X z) ∈ ball f'.center f'.radius := by
  refine ⟨rescaledScalarFactor f hL r, rfl, rfl, le_rfl,
    rescaled_value_eq f hL r, fun p X z hr0 hrL hmem =>
      rescaled_ball_mem f hL r p X z hr0 hrL hmem⟩

end Hilbert16.TerminalModels
