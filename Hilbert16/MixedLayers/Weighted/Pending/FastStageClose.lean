import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall
/-!
# The two stages agree at the band after the ratio
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Chart comparison lemmas. -/

/- Proof sketch. If `0 ≤ t`: `‖t + c‖ ^ 2 = t ^ 2 + 2 t c.re + ‖c‖ ^ 2`
(`Complex.sq_norm`, `Complex.normSq_apply`) `≥ t ^ 2 - t ‖c‖ + ‖c‖ ^ 2 ≥ (3/4) ‖c‖ ^ 2`
(by `hre`), so `‖t + c‖ ≥ ‖c‖ / 2`. If `t < 0`, then `-N < t` gives `|t| < N` and
`‖t + c‖ ≥ ‖c‖ - |t| ≥ ‖c‖ - N ≥ ‖c‖ / 2` since `‖c‖ > 64 (N + 1)` (`norm_sub_norm_le`,
`Complex.norm_real`). -/

/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. In the damped model every intercept is positive (`S.damped_rates h`),
and `mixedLeftCost S false μ = ∑ j, S.left.intercept j * μ (castAdd _ j)` (unfold
`mixedChartLeftCharge`, `mixedLeftCost`; `if false` reduces). Compare termwise
(`Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left`, `Nat.cast_le.mpr (hνμ _)`); the same for
the right charge with `Fin.natAdd`. -/

/- Chart comparison lemmas. -/

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `mixedChartField S η 0 v` is `profileTaylorCoefficient (p := 0) 0 _ 0`, the
empty jet (`complexProfileJet []`) divided by an empty product, i.e. the field value at
zero fast profiles: `S.field.value (Fin.append (Fin.append (Fin.append 0 0) (fun _ => v)) η)`
(`List.finRange`/`flatMap` of `replicate 0` is `[]`; check the `Fin.append` bookkeeping by
`funext`/`Fin.addCases`). In the damped model `S.stateCenter = 0` (`S.damped_center h`), so
for `‖v‖ < S.stateRadius` this value is `0` by `S.fast_vanishing` (zero profiles have norm
`0 < S.profileRadius`). Thus the function is eventually `0` near `v = 0`
(`Metric.ball_mem_nhds`), and all its iterated derivatives at `0` vanish
(`Filter.EventuallyEq.iteratedDeriv_eq`, `iteratedDeriv_const`/`iteratedDeriv_zero_fun`). -/

/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `mixedStateComposition` and `mixedStateTaylorPolynomial` with
`N = additiveFastDegree μ`. The Taylor polynomial is a finite sum of monomials
`monomial (κ, j) (iteratedDeriv j (F κ) 0 / j!)` (`finiteFastPolynomial`); `eval₂Hom` sends
such a monomial to `C r * X^κ * P ^ j` with `P = finiteFastPolynomial N φ`. Its coefficient
at `μ` vanishes unless `κ ≤ μ` (the coefficient of `X^κ * Q` at `μ` is `Q.coeff (μ - κ)` or
`0`, `MvPolynomial.coeff_X_mul'`/`coeff_monomial_mul'`), so only `κ ≤ μ` rows matter, and
these Taylor coefficients agree by `hF`. The coefficient of `P ^ j` at any `ν ≤ μ` only
reads `P.coeff ρ` for `ρ ≤ ν` (induction on `j`, `coeff_mul`), which agree by
`finiteFastPolynomial_coeff` and `hφ`. -/

/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. As in `stageClose_mixedStateComposition_congr`, the coefficient at `μ` is a finite
sum over Taylor monomials `(κ, j)` of `T κ j * (X^κ * P ^ j).coeff μ` with
`P = finiteFastPolynomial N φ`. The row `κ = 0` vanishes by `hF`. For `κ ≠ 0`,
`(X^κ * P^j).coeff μ = (P^j).coeff (μ - κ)` when `κ ≤ μ` (else `0`), and `(P ^ j).coeff ν`
for `ν ≤ μ - κ` only reads `P.coeff ρ` with `ρ ≤ μ - κ`; such `ρ` satisfy `ρ ≤ μ` and
`ρ ≠ μ` (some coordinate of `κ` is positive). Conclude with `hφ`. -/

/- Chart comparison lemmas. -/

/- Proof sketch. Write `F k = step^[k] init`. First show, by strong induction on `rank i`,
that `F k i = F k' i` whenever `rank i < k` and `rank i < k'`: for `k = k₀ + 1`,
`F k i = step (F k₀) i` (`Function.iterate_succ_apply'`), and `F k₀`, `F k₀'` agree on all
`j` with `rank j < rank i` by the induction hypothesis, so `hloc` applies. Then
`triangularFix rank step init i = F (rank i + 1) i = step (F (rank i)) i`, and
`F (rank i)` agrees with `triangularFix rank step init` at every `j` with `rank j < rank i`
(both are stable values: `rank j < rank j + 1` and `rank j < rank i`); conclude by `hloc`. -/

/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `fastGraphCoeff` and apply `stageClose_triangularFix_eq` with
`rank = additiveFastDegree`. Locality of `fastGraphStep S c η` at `μ`: for `μ = 0` both
sides are `0`; otherwise use `stageClose_mixedStateComposition_congr_strict` with
`F = fastField S η` (its row `0` is the zero function: `fastField`, `if_pos rfl`, and
`iteratedDeriv` of the zero function is `0`, `iteratedDeriv_const`/`iteratedDeriv_zero`), and
note that `ν ≤ μ`, `ν ≠ μ` imply `additiveFastDegree ν < additiveFastDegree μ`
(`Finset.sum_lt_sum`). -/

/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `mixedChartImbalance S μ = B - A` with `B ≥ 0` (`stageClose_mixedChartCharge_mono` with
`0 ≤ μ`, and both charges vanish at `0`: unfold, `Nat.cast_zero`, `mul_zero`), so
`(imb : ℝ) > -N` from `hA`. Apply `stageClose_half_norm_le_norm_real_add` with `t = (imb : ℝ)`,
`N` cast to `ℝ`, `hx.1`, `hx.2.1`; rewrite `((imb : ℚ) : ℂ) = ((imb : ℝ) : ℂ)`
(`Complex.ofReal_ratCast`/`Rat.cast` coercions). -/

/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `hA` makes `leftTrunc` the universal graph at `μ`. By
`stageClose_mixedStateComposition_congr` the right side equals
`mixedStateComposition S (fastField S x.2.2) (fun ν => fastGraph S ν x) μ`: rows `κ ≠ 0` of
`fastField` are those of `mixedChartField`; row `0` has zero Taylor coefficients on both
sides (`stageClose_mixedChartField_zero_row`, using `‖x.2.2 - center‖ < ρ ≤ S.parameterRadius`); and
for `ν ≤ μ`, `A ν ≤ A μ < N` (`stageClose_mixedChartCharge_mono`), so `leftTrunc` is the identity
there. If `μ = 0` both sides vanish (`stageClose_fastGraphCoeff_fix`, `fastGraphStep`, `if_pos`; the
composition at `0` is the `(0, 0)` Taylor coefficient of row `0`, again
`stageClose_mixedChartField_zero_row` — or apply the congruence with row `0` replaced first). Otherwise
`stageClose_fastGraphCoeff_fix` gives `fastGraph S μ x = comp / (imb + x.1)` and the divisor is nonzero
by `stageClose_fastGraph_divisor` (`‖x.1‖ > 0` from `hx.1`); `mul_div_cancel₀`. -/

/- Field rows are analytic in the state on the damped state disc, and their
Taylor coefficients obey a geometric Cauchy bound. The box sum is the
degree-uniform input to a bound on `mixedStateComposition`. -/

/-- The unit direction of one real or imaginary coordinate. -/
private def stageClose_slotDirection {d : ℕ} (slot : ComplexDerivativeSlot d) : ComplexSpace d :=
  Pi.single slot.1 (if slot.2 then Complex.I else 1)

private theorem deriv_affine_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {G : E → ℂ} {y v : E} (hG : DifferentiableAt ℂ G y) :
    deriv (fun t : ℂ => G (y + t • v)) 0 = fderiv ℂ G y v := by
  let L : ℂ → E := fun t => y + t • v
  have hL : HasDerivAt L v 0 := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const y
  have hG' : HasFDerivAt G (fderiv ℂ G y) (L 0) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hG' hL.hasFDerivAt
  calc
    deriv (fun t : ℂ => G (y + t • v)) 0 = deriv (G ∘ L) 0 := rfl
    _ = fderiv ℂ G y v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem stageClose_fderiv_real_eq_complex_apply {d : ℕ} {g : ComplexSpace d → ℂ} {y v : ComplexSpace d}
    (hg : DifferentiableAt ℂ g y) : (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  have hrr : fderiv ℝ g y = (fderiv ℂ g y).restrictScalars ℝ := hg.fderiv_restrictScalars ℝ
  rw [hrr]
  exact congrFun (ContinuousLinearMap.coe_restrictScalars' (fderiv ℂ g y)) v

private theorem stageClose_norm_slot_direction {d : ℕ} (slot : ComplexDerivativeSlot d) :
    ‖stageClose_slotDirection slot‖ = 1 := by
  obtain ⟨j, im⟩ := slot
  simp only [stageClose_slotDirection, Pi.norm_single]
  by_cases h : im <;> simp [h, Complex.norm_I]

private theorem stageClose_complexIndependentJet_cons_slice {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {slot : ComplexDerivativeSlot d}
    {word : List (ComplexDerivativeSlot d)}
    (hf : DifferentiableAt ℂ (complexIndependentJet word f) x) :
    complexIndependentJet (slot :: word) f x =
      deriv (fun w : ℂ => complexIndependentJet word f (x + w • stageClose_slotDirection slot)) 0 := by
  obtain ⟨j, im⟩ := slot
  simp only [complexIndependentJet, stageClose_slotDirection]
  rw [stageClose_fderiv_real_eq_complex_apply hf]
  exact (deriv_affine_apply hf).symm

private theorem stageClose_analyticOnNhd_complexIndependentJet {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (word : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) U := by
  induction word with
  | nil => simpa only [complexIndependentJet] using hf
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (complexIndependentJet word f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U, (fderiv ℂ (complexIndependentJet word f) y) (stageClose_slotDirection (j, im)) =
        complexIndependentJet ((j, im) :: word) f y := by
      intro y hy
      simp only [complexIndependentJet, stageClose_slotDirection]
      exact (stageClose_fderiv_real_eq_complex_apply (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (complexIndependentJet word f)) U := ih.fderiv
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (complexIndependentJet word f) y) (stageClose_slotDirection (j, im))) U :=
      (ContinuousLinearMap.apply ℂ ℂ (stageClose_slotDirection (j, im))).comp_analyticOnNhd hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (complexIndependentJet word f) y) (stageClose_slotDirection (j, im)))
        (complexIndependentJet ((j, im) :: word) f) U :=
      fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

/-- An independent jet on a ball costs one radius share per derivative order. -/
private theorem stageClose_complexIndependentJet_bound_of_ball {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {R M : ℝ} (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M) (word : List (ComplexDerivativeSlot d))
    {δ : ℝ} (hδ : 0 < δ) {y : ComplexSpace d}
    (hy : y ∈ Metric.ball x (R - word.length * δ)) :
    ‖complexIndependentJet word f y‖ ≤ M / δ ^ word.length := by
  induction word generalizing y with
  | nil =>
    simp only [complexIndependentJet, List.length_nil, Nat.cast_zero, zero_mul, sub_zero,
      pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hlen : ((((j, im) :: word).length : ℕ) : ℝ) = (word.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hvn : ‖stageClose_slotDirection (j, im)‖ = 1 := stageClose_norm_slot_direction (j, im)
    have hjetana : AnalyticOnNhd ℂ (complexIndependentJet word f) (Metric.ball x R) :=
      stageClose_analyticOnNhd_complexIndependentJet Metric.isOpen_ball hana word
    have hmem0 : dist y x < R - ((word.length : ℝ) + 1) * δ := Metric.mem_ball.mp hy
    have hUmem : y ∈ Metric.ball x R := by
      refine Metric.mem_ball.mpr ?_
      have hnonneg : 0 ≤ ((word.length : ℝ) + 1) * δ :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hδ.le
      exact lt_of_lt_of_le hmem0 (sub_le_self R hnonneg)
    have hdiffAt : DifferentiableAt ℂ (complexIndependentJet word f) y :=
      (hjetana.differentiableOn).differentiableAt (Metric.isOpen_ball.mem_nhds hUmem)
    have hstep : complexIndependentJet ((j, im) :: word) f y =
        deriv (fun w : ℂ => complexIndependentJet word f
          (y + w • stageClose_slotDirection (j, im))) 0 :=
      stageClose_complexIndependentJet_cons_slice hdiffAt
    rw [hstep]
    have hSana : AnalyticOnNhd ℂ
        (fun t : ℂ => complexIndependentJet word f (y + t • stageClose_slotDirection (j, im)))
        ((fun t : ℂ => y + t • stageClose_slotDirection (j, im)) ⁻¹' Metric.ball x R) := by
      intro t ht
      have hline : AnalyticAt ℂ (fun u : ℂ => y + u • stageClose_slotDirection (j, im)) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact AnalyticAt.comp_of_eq (hjetana (y + t • stageClose_slotDirection (j, im)) ht) hline rfl
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun t : ℂ => y + t • stageClose_slotDirection (j, im)) ⁻¹' Metric.ball x R := by
      intro t ht
      have htnorm : ‖t‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
      have htri : dist (y + t • stageClose_slotDirection (j, im)) x ≤
          dist y x + ‖t‖ * ‖stageClose_slotDirection (j, im)‖ := by
        have e2 : (y + t • stageClose_slotDirection (j, im)) - x =
            (y - x) + t • stageClose_slotDirection (j, im) := by abel
        calc
          dist (y + t • stageClose_slotDirection (j, im)) x
              = ‖(y + t • stageClose_slotDirection (j, im)) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + t • stageClose_slotDirection (j, im)‖ := by rw [e2]
          _ ≤ ‖y - x‖ + ‖t • stageClose_slotDirection (j, im)‖ := norm_add_le _ _
          _ = dist y x + ‖t‖ * ‖stageClose_slotDirection (j, im)‖ := by rw [dist_eq_norm, norm_smul]
      rw [hvn] at htri
      have hdist : dist (y + t • stageClose_slotDirection (j, im)) x < R := by
        have hle : dist (y + t • stageClose_slotDirection (j, im)) x ≤ dist y x + δ := by
          calc
            dist (y + t • stageClose_slotDirection (j, im)) x ≤ dist y x + ‖t‖ := by simpa using htri
            _ ≤ dist y x + δ := add_le_add_right htnorm (dist y x)
        have hnonneg : 0 ≤ (word.length : ℝ) * δ :=
          mul_nonneg (Nat.cast_nonneg _) hδ.le
        have hlt : dist y x + δ < R := by
          calc
            dist y x + δ < R - ((word.length : ℝ) + 1) * δ + δ := add_lt_add_left hmem0 δ
            _ = R - (word.length : ℝ) * δ := by ring
            _ ≤ R := sub_le_self _ hnonneg
        exact lt_of_le_of_lt hle hlt
      exact Metric.mem_ball.mpr hdist
    have hdiffCl : DiffContOnCl ℂ
        (fun t : ℂ => complexIndependentJet word f (y + t • stageClose_slotDirection (j, im)))
        (Metric.ball (0 : ℂ) δ) :=
      (hSana.differentiableOn).diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖complexIndependentJet word f (y + z • stageClose_slotDirection (j, im))‖ ≤
          M / δ ^ word.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
      have hzmem : y + z • stageClose_slotDirection (j, im) ∈ Metric.ball x (R - word.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • stageClose_slotDirection (j, im)) x ≤
            dist y x + ‖z‖ * ‖stageClose_slotDirection (j, im)‖ := by
          have e2 : (y + z • stageClose_slotDirection (j, im)) - x =
              (y - x) + z • stageClose_slotDirection (j, im) := by abel
          calc
            dist (y + z • stageClose_slotDirection (j, im)) x
                = ‖(y + z • stageClose_slotDirection (j, im)) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • stageClose_slotDirection (j, im)‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖z • stageClose_slotDirection (j, im)‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖stageClose_slotDirection (j, im)‖ := by rw [dist_eq_norm, norm_smul]
        rw [hvn, hznorm] at htri
        calc
          dist (y + z • stageClose_slotDirection (j, im)) x ≤ dist y x + δ := by simpa using htri
          _ < R - ((word.length : ℝ) + 1) * δ + δ := add_lt_add_left hmem0 δ
          _ = R - (word.length : ℝ) * δ := by ring
      exact ih hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiffCl hsphere
    have hpow : (M / δ ^ word.length) / δ = M / δ ^ (word.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy

private theorem mixedOutputJet_zero_fun (C : MixedCertificate K S) (word : List (Fin a)) :
    mixedOutputJet C (fun _ => (0 : ℂ)) word = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      simp [mixedOutputJet, ih]

private theorem fastValue_zero_of_not_natural {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (aword : List (Fin a)) (ν : ℝ)
    (hν : ¬ ∃ r : ℕ, (r : ℝ) = ν) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν stage p y = 0 := by
  unfold fastValue
  have hshift : fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν stage p y = fun _ => 0 := by
    funext v
    simp [fastValueShift, fastBaseValueAt, hν]
  rw [hshift]
  exact congrFun (mixedOutputJet_zero_fun C aword) 0

private theorem smallTaylorCoeff_zero {p n : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ : (Fin p → ℂ) × ComplexSpace n => (0 : ℂ)) y β = 0 := by
  simp [smallTaylorCoeff]

private theorem flagPresentation_extract_zero_of_value_zero
    {E : FlagChartExtension D} (P : FlagPresentation E)
    (hP : P.value = fun _ => (0 : ℂ)) (j : ℕ) (hj : j ≤ m) (α : Space j) :
    P.extract j hj α = fun _ => 0 := by
  classical
  funext x
  simp [FlagPresentation.extract, hP, smallTaylorCoeff_zero]

private theorem complexIndependentJet_zero_fun {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      simp [Hilbert16.Blueprint.complexIndependentJet, ih]

/-- A power of `t` against `exp (-(a t))` is at most a factorial constant times `exp (-(a/2) t)`. -/
private theorem fastStage_pow_mul_exp_le (L : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ L * Real.exp (-(a * t)) ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t)) := by
  have hx : 0 ≤ a / 2 * t := by positivity
  have hfac : (0 : ℝ) < (Nat.factorial L : ℝ) := by exact_mod_cast Nat.factorial_pos L
  have h1 : (a / 2 * t) ^ L / (Nat.factorial L : ℝ) ≤ Real.exp (a / 2 * t) :=
    Real.pow_div_factorial_le_exp (a / 2 * t) hx L
  have h2 : (a / 2 * t) ^ L ≤ (Nat.factorial L : ℝ) * Real.exp (a / 2 * t) := by
    rw [div_le_iff₀ hfac] at h1
    linarith
  have hsc : t = (a / 2 * t) * (2 / a) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
  have h3 : t ^ L = (a / 2 * t) ^ L * (2 / a) ^ L := by
    rw [← mul_pow, ← hsc]
  have hpos : (0 : ℝ) ≤ (2 / a) ^ L := by positivity
  have h4 : t ^ L ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) := by
    rw [h3]
    calc (a / 2 * t) ^ L * (2 / a) ^ L ≤ ((Nat.factorial L : ℝ) * Real.exp (a / 2 * t)) * (2 / a) ^ L :=
          mul_le_mul_of_nonneg_right h2 hpos
      _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) := by ring
  have h5 : t ^ L * Real.exp (-(a * t)) ≤
      (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) * Real.exp (-(a * t)) :=
    mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
  have h6 : Real.exp (a / 2 * t) * Real.exp (-(a * t)) = Real.exp (-(a / 2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc t ^ L * Real.exp (-(a * t))
      ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) * Real.exp (-(a * t)) := h5
    _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * (Real.exp (a / 2 * t) * Real.exp (-(a * t))) := by ring
    _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t)) := by rw [h6]

/-- Constant bookkeeping of the natural-charge bound: the Cauchy radius `c₀ δ / (W t)` and the ball bound
`K exp (-(a t))` give the claimed bound with `N = L`, `ac = a / 2`, `Kc = K (L+1)^L c₀^{-L} L! (2/a)^L`. -/
private theorem fastPreChart_natural_bound_arith (K a c₀ δ W t : ℝ) (L : ℕ) (hK : 0 ≤ K) (ha : 0 < a)
    (hc : 0 < c₀) (hδ : 0 < δ) (hW : 1 ≤ W) (ht : 0 < t) :
    K * Real.exp (-(a * t)) / ((c₀ * δ / (W * t)) / ((L : ℝ) + 1)) ^ L ≤
      K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * ((Nat.factorial L : ℝ) * (2 / a) ^ L) * δ⁻¹ ^ L * W ^ L *
        Real.exp (-(a / 2 * t)) := by
  have hW0 : 0 < W := by linarith
  have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hpow := fastStage_pow_mul_exp_le L ha ht.le
  have hc' : c₀ ≠ 0 := hc.ne'
  have hδ' : δ ≠ 0 := hδ.ne'
  have hW' : W ≠ 0 := hW0.ne'
  have ht' : t ≠ 0 := ht.ne'
  have hL' : (L : ℝ) + 1 ≠ 0 := hL.ne'
  have heq : K * Real.exp (-(a * t)) / ((c₀ * δ / (W * t)) / ((L : ℝ) + 1)) ^ L =
      K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L * (t ^ L * Real.exp (-(a * t))) := by
    simp only [div_div, div_pow, mul_pow, inv_pow, div_div_eq_mul_div]
    first
      | (field_simp; ring1)
      | (field_simp; done)
  rw [heq]
  have hK' : 0 ≤ K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpow hK'
  calc K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L * (t ^ L * Real.exp (-(a * t)))
      ≤ K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L *
          ((Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t))) := hmul
    _ = K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * ((Nat.factorial L : ℝ) * (2 / a) ^ L) * δ⁻¹ ^ L * W ^ L *
          Real.exp (-(a / 2 * t)) := by ring

/-- The two stages agree at band `k + 1` up to `e^{-a 2^p}` on bin `p` (Gevrey/full replacement at the ratio's fringe, `lem:mixed-small-formal`, `lem:mixed-fast-gevrey`), with the finite pole-preserving loss `delta⁻¹ ^ N` of a separation margin `delta` of the ratio at the extraction point `pointAt (ratioNode + 1) x` (the stage-false value is meromorphic in the retained ratio `C`, `|C| ≍ 2^p` on the bin, so the Cauchy radius in the early-slot directions is `c₀ δ / (W^{m+1} 2^p)` at points whose scales from band `k + 1` on are at most `W` (`fastPreChart_natural_ball_bound`); the loss `(W^{m+1} 2^p/δ)^N` is absorbed by `exp (-(a - ac) 2^p)` and `W^N`, `δ^{-N}`; transversality at the fringe, `08-mixed.tex:1057–1061`). Source: `08-mixed.tex:664–670,707–768,1056–1137`. -/
theorem fastPreChart_stage_close (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (aword : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (α : Space (g.ratioNode.val + 1))
      (word : List (ComplexDerivativeSlot (n + k))),
      ∃ (Kc : ℝ) (ac : ℝ) (N : ℕ),
        0 < ac ∧
          ∀ (p : ℤ) (W delta : ℝ) (x : ComplexSpace (n + k)),
            1 ≤ W →
            0 < delta →
            delta ≤ 1 →
            ((fastPoleRatio g (fastExtension D)).Regular ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x) ∧
              poleRatioSector (1 / 256)
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) ∧
              (fastPoleLattices S ν).Separated
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) delta) →
              poleRatioTransverse
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) →
              complexOrdinaryPart x ∈ κ.box →
              x ∈
                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
                        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
                        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
                        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
                          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
                            p))).extractDomain
                    (g.ratioNode.val + 1) →
                x ∈
                    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                          (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                          (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                          (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
                          (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
                            (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                              p))).extractDomain
                      (g.ratioNode.val + 1) →
                  binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
                  (∀ l : Fin m, g.ratioNode.val + 1 ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
                    (∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
                        ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted (g.ratioNode.val + 1)
                              t x‖ ≤
                          W) →
                      ‖complexIndependentJet word
                            (fun (y : ComplexSpace (n + k)) =>
                              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                                      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                                        false p)
                                      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                                        ν false p)
                                      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
                                      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
                                        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                          κ.parameter ν false p))).extract
                                  (g.ratioNode.val + 1) g.ratioNode.isLt α y -
                                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                                      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                                        p)
                                      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                                        ν true p)
                                      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
                                      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
                                        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                          κ.parameter ν true p))).extract
                                  (g.ratioNode.val + 1) g.ratioNode.isLt α y)
                            x‖ ≤
                        Kc * delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * 2 ^ p)) := by
  intro ν hν α word
  by_cases hnat : ∃ r : ℕ, (r : ℝ) = ν
  · obtain ⟨K, a', c₀, N₁, hK, ha', hc₀, hball⟩ :=
      fastPreChart_natural_ball_bound h g Φ κ aword ν hν hnat α
    refine ⟨K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
        ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length), a' / 2, N₁ + (m + 1) * word.length,
        half_pos ha', ?_⟩
    intro p W delta x hW hdelta hdelta1 hpole htrans hbox hx hx' hbin hscale hshift
    obtain ⟨hana, hbnd⟩ := hball p W delta x hW hdelta hdelta1 hpole htrans hbox hx hx' hbin hscale hshift
    have hWpos : 0 < W := lt_of_lt_of_le one_pos hW
    have ht : (0 : ℝ) < 2 ^ p := by positivity
    have hRpos : 0 < c₀ * delta / (W ^ (m + 1) * 2 ^ p) :=
      div_pos (mul_pos hc₀ hdelta) (mul_pos (pow_pos hWpos _) ht)
    have hL1 : (0 : ℝ) < (word.length : ℝ) + 1 := by positivity
    have hL1' : (word.length : ℝ) + 1 ≠ 0 := hL1.ne'
    have hδ' : 0 < c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1) := div_pos hRpos hL1
    have hWne : W ≠ 0 := hWpos.ne'
    have hWmne : W ^ (m + 1) ≠ 0 := pow_ne_zero _ hWne
    have htne : (2 : ℝ) ^ p ≠ 0 := ht.ne'
    have hcne : c₀ ≠ 0 := hc₀.ne'
    have hdne : delta ≠ 0 := hdelta.ne'
    have hsub : c₀ * delta / (W ^ (m + 1) * 2 ^ p) - (word.length : ℝ) *
        (c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1)) =
          c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
    have hy : x ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p) - (word.length : ℝ) *
        (c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1))) := by
      rw [Metric.mem_ball, dist_self, hsub]
      exact hδ'
    have hjet := stageClose_complexIndependentJet_bound_of_ball hana hbnd word hδ' hy
    have hK' : 0 ≤ K * delta⁻¹ ^ N₁ * W ^ N₁ :=
      mul_nonneg (mul_nonneg hK (pow_nonneg (inv_nonneg.mpr hdelta.le) _)) (pow_nonneg hWpos.le _)
    have harith := fastPreChart_natural_bound_arith (K * delta⁻¹ ^ N₁ * W ^ N₁) a' c₀ delta (W ^ (m + 1))
      (2 ^ p) word.length hK' ha' hc₀ hdelta (one_le_pow₀ hW) ht
    have hd1 : 1 ≤ delta⁻¹ := (one_le_inv₀ hdelta).mpr hdelta1
    have hdpow : delta⁻¹ ^ (N₁ + word.length) ≤ delta⁻¹ ^ (N₁ + (m + 1) * word.length) :=
      pow_le_pow_right₀ hd1 (by first | nlinarith | exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) _)
    have hKc : 0 ≤ K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
        ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length) := by positivity
    refine hjet.trans (le_trans harith ?_)
    calc _ = (K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
            ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length)) *
            delta⁻¹ ^ (N₁ + word.length) * W ^ (N₁ + (m + 1) * word.length) *
            Real.exp (-(a' / 2 * 2 ^ p)) := by ring
      _ ≤ (K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
            ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length)) *
            delta⁻¹ ^ (N₁ + (m + 1) * word.length) * W ^ (N₁ + (m + 1) * word.length) *
            Real.exp (-(a' / 2 * 2 ^ p)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdpow hKc)
              (pow_nonneg hWpos.le _)) (Real.exp_pos _).le
  · refine ⟨0, 1, 0, by norm_num, ?_⟩
    intro p W delta x hW hdelta hdelta1 hpole _htrans _hbox hx hx' hbin _hscale hshift
    let B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
    let P₀ := B.withRoomValue
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))
    let P₁ := B.withRoomValue
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p))
    have hP₀ : P₀.value = fun _ => (0 : ℂ) := by
      funext y
      dsimp [P₀, B, FlagPresentation.withRoomValue]
      exact fastValue_zero_of_not_natural g Φ κ aword ν hnat false p y
    have hP₁ : P₁.value = fun _ => (0 : ℂ) := by
      funext y
      dsimp [P₁, B, FlagPresentation.withRoomValue]
      exact fastValue_zero_of_not_natural g Φ κ aword ν hnat true p y
    have hE₀ := flagPresentation_extract_zero_of_value_zero P₀ hP₀ (g.ratioNode.val + 1)
      g.ratioNode.isLt α
    have hE₁ := flagPresentation_extract_zero_of_value_zero P₁ hP₁ (g.ratioNode.val + 1)
      g.ratioNode.isLt α
    have hdiff : (fun y => P₀.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
        P₁.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y) = fun _ => (0 : ℂ) := by
      funext y
      simp [hE₀, hE₁]
    change ‖complexIndependentJet word
      (fun y => P₀.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
        P₁.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y) x‖ ≤ _
    rw [hdiff, complexIndependentJet_zero_fun]
    simp

end Hilbert16.MixedLayers
