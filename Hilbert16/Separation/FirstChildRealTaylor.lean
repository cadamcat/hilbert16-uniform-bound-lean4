import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DerivativeBudget
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.SourceGeometry
/-!
The first retained child controls every additional rate factor in a
dependent Taylor budget. Taking real parts removes the imaginary linear
scale terms exactly; the background and weighted first-order errors
remain explicit. Source: §3, lines 990–997.
-/

open Set Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- Once all earlier coefficients vanish, every extra child-rate factor
is bounded by the first retained child's rate, even across skipped indices. -/
theorem dependent_rate_power_sum_le_first_child {i : ι} {r child : Fin m} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (hbudget : (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
      (A.test i).path.rate l u) ≤ 6 * (A.test i).path.rate r u) (s : ℕ) :
    (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
      (A.test i).path.rate l u ^ (s + 1)) ≤
      6 * (A.test i).path.rate r u * (A.test i).path.rate child u ^ s := by
  have hroom : ((A.test i).geometry.room true child).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hchildRate := (A.test i).geometry.rates_positive true child u hroom
  calc
    _ ≤ ∑ l, (|F.coefficient r l| * (A.test i).path.scale l u *
        (A.test i).path.rate l u) * (A.test i).path.rate child u ^ s := by
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : l < child
      · simp only [hbefore l hl, abs_zero, zero_mul, le_refl]
      · have hcl : child ≤ l := le_of_not_gt hl
        have hrate := (A.test i).geometry.rates_positive true l u
          (by rwa [(A.test i).geometry.common_start])
        have horder : (A.test i).path.rate l u ≤ (A.test i).path.rate child u := by
          rcases eq_or_lt_of_le hcl with rfl | hlt
          · exact le_rfl
          · exact ((A.test i).geometry.real_rate_order true child child l u hroom hlt).le
        calc
          _ = (|F.coefficient r l| * (A.test i).path.scale l u *
              (A.test i).path.rate l u) * (A.test i).path.rate l u ^ s := by
            rw [pow_succ]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hrate.le horder s)
            (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hrate.le)
    _ = (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
        (A.test i).path.rate l u) * (A.test i).path.rate child u ^ s := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (pow_nonneg hchildRate.le s)

/-- Imaginary linear child terms cancel in the exact real triangular
equation, leaving the two weighted Taylor budgets and the actual background. -/
theorem abs_band_dependent_log_real_error_le_of_scale_bounds
    {i : ι} {sign : Bool} {j r child : Fin m} {z : ℂ}
    (hr : r ∉ Set.range F.freeNode)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0) {K ε B : ℝ}
    (hbackground : |(((A.test i).geometry.determination sign j).background z r).re -
      (A.test i).path.referenceBackground z.re r| ≤ B)
    (hscale : ∀ l, child ≤ l →
      ‖((A.test i).geometry.determination sign j).scale l z -
          ((A.test i).path.scale l z.re : ℂ) - Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale l z.re * (A.test i).path.rate l z.re : ℝ) : ℂ)‖ ≤
        K * z.im ^ 2 * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re ^ 2 +
          ε * |z.im| * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re) :
    |(((A.test i).geometry.determination sign j).logarithm r z).re -
        (A.test i).path.referenceLog r z.re| ≤
      K * z.im ^ 2 * (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
        (A.test i).path.rate l z.re ^ 2) +
      ε * |z.im| * (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
        (A.test i).path.rate l z.re) + B := by
  classical
  let P := (A.test i).path
  let D := (A.test i).geometry.determination sign j
  let e : Fin m → ℝ := fun l => (D.scale l z).re - P.scale l z.re
  have hterms (l : Fin m) : |F.coefficient r l * e l| ≤
      K * z.im ^ 2 * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re ^ 2) +
        ε * |z.im| * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re) := by
    by_cases hl : l < child
    · simp only [hbefore l hl, zero_mul, abs_zero, mul_zero, add_zero, le_refl]
    · have hraw := hscale l (le_of_not_gt hl)
      have hreal : |e l| ≤ K * z.im ^ 2 * P.scale l z.re * P.rate l z.re ^ 2 +
          ε * |z.im| * P.scale l z.re * P.rate l z.re := by
        simpa [e] using (Complex.abs_re_le_norm _).trans hraw
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hreal (abs_nonneg _)).trans_eq (by ring)
  have heq : (D.logarithm r z).re - P.referenceLog r z.re =
      (∑ l, F.coefficient r l * e l) + ((D.background z r).re - P.referenceBackground z.re r) := by
    rw [dependent_real_equation (A.test i).geometry hz hr,
      P.dependent_agreement r z.re (path_start_lt_of_band_mem (A.test i).geometry hz) hr]
    simp only [e, FreePath.scale, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq]
  calc
    _ ≤ |∑ l, F.coefficient r l * e l| +
        |(D.background z r).re - P.referenceBackground z.re r| := abs_add_le _ _
    _ ≤ (∑ l, |F.coefficient r l * e l|) + B :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) hbackground
    _ ≤ (∑ l, (K * z.im ^ 2 * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re ^ 2) +
        ε * |z.im| * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re))) + B :=
      add_le_add (Finset.sum_le_sum fun l _ => hterms l) le_rfl
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

variable {Tag : Type} {C : PacketCore Tag F n b}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- Actual dependent real-log errors retain the FIRST child's rate in the
quadratic term and keep the weighted first-order and background terms explicit. -/
theorem exists_band_dependent_first_child_real_error_threshold
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (j r child : Fin m) (z : ℂ), j ≤ p → p ≤ child →
        r ∉ Set.range F.freeNode → (∀ l, l < child → F.coefficient r l = 0) →
        z ∈ ((A.test i).geometry.room sign j).domain → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        |(((A.test i).geometry.determination sign j).logarithm r z).re -
            (A.test i).path.referenceLog r z.re| ≤
          6 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * z.im ^ 2 *
            (A.test i).path.rate r z.re * (A.test i).path.rate child z.re +
          6 * (rawScaleTaylorError A).value z.re * |z.im| * (A.test i).path.rate r z.re +
          (R.taylorOrder + 2 : ℝ) * A.commonBound * |z.im| := by
  obtain ⟨taylor, hbase, htaylor⟩ := exists_band_scale_quadratic_taylor_threshold Q base
  obtain ⟨budget, htaylorReady, hbudget⟩ := exists_dependent_derivative_budget_threshold taylor
  obtain ⟨far, hbudgetReady, hgeometry⟩ := exists_coupled_threshold_error_and_height budget zero_lt_one
  refine ⟨far, fun i u h => hbase i u (htaylorReady i u (hbudgetReady i u h)), ?_⟩
  intro i sign j r child z hjp hpchild hr hbefore hz hready hmargin hheight
  let K : ℝ := (8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hε := (rawScaleTaylorError A).nonnegative z.re
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hbudgetCenter := hbudgetReady i z.re hready
  have htaylorCenter := htaylorReady i z.re hbudgetCenter
  have hfirst := hbudget i r z.re hu hbudgetCenter hr
  have hsecond : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re ^ 2) ≤
      6 * (A.test i).path.rate r z.re * (A.test i).path.rate child z.re := by
    simpa only [pow_one] using dependent_rate_power_sum_le_first_child hu hbefore hfirst 1
  have hunit := (hgeometry i z.re hready
    ((A.test i).geometry.commonStart_lt_of_mem_room hz)).2 sign j z rfl hz
  have hbackground : |(((A.test i).geometry.determination sign j).background z r).re -
      (A.test i).path.referenceBackground z.re r| ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound * |z.im| := by
    have h := norm_band_background_linear_remainder_le i sign j r hz hunit
    simpa using (Complex.abs_re_le_norm _).trans h
  have hscales (l : Fin m) (hl : child ≤ l) :=
    htaylor i sign j l z hjp (hpchild.trans hl) hz htaylorCenter hmargin hheight
  have hreal := abs_band_dependent_log_real_error_le_of_scale_bounds hr hz hbefore hbackground hscales
  have hquadratic := mul_le_mul_of_nonneg_left hsecond (mul_nonneg hK (sq_nonneg z.im))
  have hlinear := mul_le_mul_of_nonneg_left hfirst (mul_nonneg hε (abs_nonneg z.im))
  exact hreal.trans (by dsimp only [K] at *; nlinarith only [hquadratic, hlinear])

end Hilbert16.Separation

#print axioms Hilbert16.Separation.dependent_rate_power_sum_le_first_child
#print axioms Hilbert16.Separation.abs_band_dependent_log_real_error_le_of_scale_bounds
#print axioms Hilbert16.Separation.exists_band_dependent_first_child_real_error_threshold
