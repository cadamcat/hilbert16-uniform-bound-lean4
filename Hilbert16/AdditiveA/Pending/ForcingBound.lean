import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.Pending.CompositionCoeff
import Hilbert16.AdditiveA.Pending.PolyMajorant
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # Majorant of the formal forcing -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Polynomial Filter Asymptotics
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The restriction `v ↦ formalField S Y v` is analytic and bounded by
`S.field.bound` on the state disk. Cauchy's estimate bounds its Taylor coefficients `c_m` by
`S.field.bound / (S.stateRadius / 2)^m`. The inner state polynomial has zero constant term, so
composing the outer Taylor polynomial through degree `k` changes the field by `O (‖u‖^(k+1))`.
Thus the `k`-th coefficient of the composite equals that of the finite polynomial composition,
`∑_{m ≤ k} c_m P^m`. Each coefficient of `P^m` is dominated by the corresponding coefficient of
the nonnegative majorant polynomial power, by `poly_majorant_facts`. -/

private lemma formalFieldArgs_analyticAt (S : AdditiveASpec) (Y : FormalPoint S) (v : ℂ) :
    AnalyticAt ℂ (formalFieldArgs S Y) v := by
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro j
      simpa [formalFieldArgs] using
        (analyticAt_const (v := Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j))) (x := v))
    · intro j
      have heq : (fun w : ℂ => formalFieldArgs S Y w
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count j))) = fun w => w := by
        funext w
        simp [formalFieldArgs]
      rw [heq]
      exact analyticAt_id
  · intro j
    simpa [formalFieldArgs] using
      (analyticAt_const (v := Y (Fin.natAdd (S.slow.count + 1) j)) (x := v))

private lemma formalField_args_mem (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius) : formalFieldArgs S Y v ∈ S.field.domain := by
  let P : ComplexSpace (S.slow.count + 1) := fun i =>
    Y (Fin.castAdd S.ordinaryDimension i)
  let X : ComplexSpace S.slow.count := fun i =>
    Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let η' : ComplexSpace S.ordinaryDimension := fun i =>
    Y (Fin.natAdd (S.slow.count + 1) i)
  have hP : ‖P‖ < ρ := by simpa [P] using hY.1
  have hη : ‖η' - complexify S.parameterCenter‖ < η := by
    simpa [η'] using hY.2
  have hXle : ‖X‖ ≤ ‖P‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg P)).2
    intro i
    simpa [X, P] using (norm_le_pi_norm P (Fin.castAdd 1 i))
  have hX : ‖X‖ < S.profileRadius := hXle.trans_lt (hP.trans_le hρS)
  have hη' : ‖η' - complexify S.parameterCenter‖ < S.parameterRadius := hη.trans_le hηS
  have hargs : formalFieldArgs S Y v =
      Fin.append (Fin.append X (fun _ : Fin 1 => v)) η' := rfl
  rw [hargs]
  exact S.larger_room X v η' hX hv hη'

private lemma formalField_analyticOn (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) :
    AnalyticOnNhd ℂ (fun v => formalField S Y v) (Metric.ball 0 S.stateRadius) := by
  intro v hv
  have hv' : ‖v‖ < S.stateRadius := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hmem := formalField_args_mem S hρS hηS hY hv'
  change AnalyticAt ℂ (S.field.value ∘ formalFieldArgs S Y) v
  exact (S.field.analytic _ hmem).comp (formalFieldArgs_analyticAt S Y v)

private lemma formalField_taylor_coeff_bound (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) :
    ∀ m, ‖iteratedDeriv m (fun v => formalField S Y v) 0 / (m.factorial : ℂ)‖ ≤
      S.field.bound / (S.stateRadius / 2) ^ m := by
  let f : ℂ → ℂ := fun v => formalField S Y v
  let r : ℝ := S.stateRadius / 2
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos S.stateRadius_positive (by norm_num)
  have hrle : r ≤ S.stateRadius := by dsimp [r]; linarith [S.stateRadius_positive]
  have hfa : AnalyticOnNhd ℂ f (Metric.ball 0 S.stateRadius) := by
    simpa [f] using formalField_analyticOn S hρS hηS hY
  have hfd : DifferentiableOn ℂ f (Metric.ball 0 S.stateRadius) := hfa.differentiableOn
  intro m
  let R : NNReal := ⟨r, hr.le⟩
  have hR : 0 < R := by exact_mod_cast hr
  have hR_eq : (R : ℝ) = r := rfl
  have hfclosed : DifferentiableOn ℂ f (Metric.closedBall 0 (R : ℝ)) := by
    intro z hz
    have hzNorm : ‖z‖ ≤ r := by
      have hz' : dist z 0 ≤ (R : ℝ) := by simpa [Metric.mem_closedBall] using hz
      rw [hR_eq] at hz'
      simpa [dist_eq_norm] using hz'
    have hzBall : z ∈ Metric.ball 0 S.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (lt_of_le_of_lt hzNorm (by dsimp [r]; linarith [S.stateRadius_positive]))
    exact ((hfa z hzBall).differentiableAt).differentiableWithinAt
  have hseries := hfclosed.hasFPowerSeriesOnBall (R := R) hR
  have hanalytic0 : AnalyticAt ℂ f 0 := hfa 0 (by
    simpa [Metric.mem_ball] using S.stateRadius_positive)
  have hcanonical := hanalytic0.hasFPowerSeriesAt
  have hseriesAt := hseries.hasFPowerSeriesAt
  have heq : cauchyPowerSeries f 0 r =
      FormalMultilinearSeries.ofScalars ℂ
        (fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)) := by
    simpa only [hR_eq] using hseriesAt.eq_formalMultilinearSeries hcanonical
  have hcoeff : (cauchyPowerSeries f 0 r m) (fun _ : Fin m => (1 : ℂ)) =
      iteratedDeriv m f 0 / (m.factorial : ℂ) := by
    have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ =>
      p m (fun _ : Fin m => (1 : ℂ))) heq
    simpa [FormalMultilinearSeries.ofScalars_apply_eq] using this
  have hfieldBound : ∀ z ∈ Metric.sphere 0 r, ‖f z‖ ≤ S.field.bound := by
    intro z hz
    have hzNorm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzBall : z ∈ Metric.ball 0 S.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm, hzNorm] using
        (show r < S.stateRadius by dsimp [r]; linarith [S.stateRadius_positive])
    exact S.field.bounded _ (formalField_args_mem S hρS hηS hY
      (by simpa [Metric.mem_ball, dist_eq_norm] using hzBall))
  have hkernel : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖z⁻¹ ^ m • z⁻¹ • f z‖ ≤ S.field.bound * r⁻¹ ^ (m + 1) := by
    intro z hz
    have hzNorm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzField : ‖f z‖ ≤ S.field.bound := hfieldBound z hz
    rw [norm_smul, norm_smul, norm_pow, norm_inv, hzNorm]
    calc
      r⁻¹ ^ m * (r⁻¹ * ‖f z‖) ≤ r⁻¹ ^ m * (r⁻¹ * S.field.bound) := by gcongr
      _ = S.field.bound * r⁻¹ ^ (m + 1) := by ring
  have hInt := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (by positivity : 0 ≤ r) hkernel
  have hval : (cauchyPowerSeries f 0 r m) (fun _ : Fin m => (1 : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), z⁻¹ ^ m • z⁻¹ • f z := by
    simpa [cauchyPowerSeries_apply] using cauchyPowerSeries_apply f (0 : ℂ) r m (1 : ℂ)
  have hnormVal : ‖(cauchyPowerSeries f 0 r m) (fun _ : Fin m => (1 : ℂ))‖ ≤
      S.field.bound / r ^ m := by
    rw [hval]
    calc
      ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), z⁻¹ ^ m • z⁻¹ • f z‖ ≤
          r * (S.field.bound * r⁻¹ ^ (m + 1)) := hInt
      _ = S.field.bound / r ^ m := by
        rw [pow_succ, div_eq_mul_inv, ← inv_pow]
        calc
          r * (S.field.bound * (r⁻¹ ^ m * r⁻¹)) =
              S.field.bound * (r⁻¹ ^ m * (r * r⁻¹)) := by ring
          _ = S.field.bound * r⁻¹ ^ m := by
            simp [mul_inv_cancel₀ hr.ne']
  rw [← hcoeff]
  simpa [r] using hnormVal

private lemma norm_power_bigO_of_le (N n : ℕ) (hn : n ≤ N) :
    (fun z : ℂ => ‖z‖ ^ (N + 1)) =O[𝓝 0] fun z => ‖z‖ ^ (n + 1) := by
  refine (IsBigOWith.of_bound (c := 1) ?_).isBigO
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (ε := (1 : ℝ)) (by norm_num)] with z hz
  have hzNorm : ‖z‖ ≤ 1 := by
    have hdist : dist z 0 < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    simpa [dist_eq_norm] using hdist.le
  have hp : n + 1 ≤ N + 1 := by omega
  have hpow : ‖z‖ ^ (N + 1) ≤ ‖z‖ ^ (n + 1) :=
    pow_le_pow_of_le_one (norm_nonneg z) hzNorm hp
  simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) _)] using hpow

private lemma formal_coeff_zero_of_high_order {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {N : ℕ}
    (hp : HasFPowerSeriesAt f p 0)
    (hdiag : ∀ n z, p n (fun _ : Fin n => z) = p.coeff n * z ^ n)
    (hO : f =O[𝓝 0] fun z => ‖z‖ ^ (N + 1)) :
    ∀ n ≤ N, p.coeff n = 0 := by
  have hmain : ∀ n, n ≤ N → p.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hsmall : f =O[𝓝 0] fun z => ‖z‖ ^ (n + 1) :=
        hO.trans (norm_power_bigO_of_le N n hn)
      have htail := hp.isBigO_sub_partialSum_pow (n + 1)
      have hpartial : (fun z => p.partialSum (n + 1) z) =O[𝓝 0]
          fun z => ‖z‖ ^ (n + 1) := by
        have h := hsmall.sub htail
        simpa [sub_sub] using h
      have hsum (z : ℂ) : p.partialSum (n + 1) z = p n (fun _ : Fin n => z) := by
        rw [FormalMultilinearSeries.partialSum]
        apply Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))
        intro i hi hne
        have hin : i < n := by simp only [Finset.mem_range] at hi; omega
        rw [hdiag i z, ih i hin (by omega)]
        simp
      have hhom : (fun z => p n (fun _ : Fin n => z)) =O[𝓝 0]
          fun z => ‖z‖ ^ (n + 1) := by
        simpa only [hsum] using hpartial
      have hzero := hhom.continuousMultilinearMap_apply_eq_zero (1 : ℂ)
      change p n (fun _ : Fin n => (1 : ℂ)) = 0
      exact hzero
  exact hmain

private lemma polynomial_eval_hasFPowerSeriesAt (P : ℂ[X]) :
    HasFPowerSeriesAt (fun z : ℂ => P.eval z)
      (FormalMultilinearSeries.ofScalars ℂ P.coeff) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Filter.univ_mem] with z _
  have hzero : ∀ n ∉ P.support, P.coeff n * z ^ n = 0 := by
    intro n hn
    have hnzero : P.coeff n = 0 := by
      by_contra hne
      exact hn (Polynomial.mem_support_iff.mpr hne)
    simp [hnzero]
  have htsum : (∑' n, P.coeff n * z ^ n) = P.eval z := by
    rw [tsum_eq_sum hzero, Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hsummable : Summable (fun n => P.coeff n * z ^ n) :=
    summable_of_ne_finset_zero (s := P.support) hzero
  have hhas : HasSum (fun n => P.coeff n * z ^ n) (P.eval z) := by
    simpa [htsum] using hsummable.hasSum
  simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hhas

/-- The `k`-th forcing coefficient along a state polynomial with coefficients
bounded by `M i` is bounded by the composition of the Cauchy majorant of the
field with the majorant polynomial. -/
theorem formal_forcing_bound (S : AdditiveASpec) {ρ η : ℝ} (hρS : ρ ≤ S.profileRadius)
    (hηS : η ≤ S.parameterRadius) (k : ℕ) {a : ℕ → ℂ} {M : ℕ → ℝ} (ha0 : a 0 = 0)
    (haM : ∀ i ≤ k, ‖a i‖ ≤ M i) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) :
    ‖iteratedDeriv k (fun h => formalField S Y (∑ i ∈ Finset.range (k + 1), a i * h ^ i)) 0 /
        (k.factorial : ℂ)‖ ≤
      ∑ m ∈ Finset.range (k + 1), S.field.bound / (S.stateRadius / 2) ^ m *
        ((∑ i ∈ Finset.range (k + 1), C (M i) * X ^ i) ^ m).coeff k := by
  let f : ℂ → ℂ := fun v => formalField S Y v
  let s : ℝ := S.stateRadius / 2
  let c : ℕ → ℂ := fun m => iteratedDeriv m f 0 / (m.factorial : ℂ)
  let d : ℕ → ℂ := fun i => if i ≤ k then a i else 0
  let g : ℝ → ℝ := fun r => ∑ i ∈ Finset.range (k + 1), ‖d i‖ * r ^ i
  let Pval : ℂ → ℂ := fun u => ∑ i ∈ Finset.range (k + 1), d i * u ^ i
  let P : ℕ → ℂ[X] := fun m =>
    ∑ i ∈ Finset.range (m + 1), C (d i) * X ^ i
  let Q : ℝ[X] := ∑ i ∈ Finset.range (k + 1), C (M i) * X ^ i
  let A : ℂ[X] := P k
  let Tpoly : ℂ[X] := ∑ m ∈ Finset.range (k + 1), C (c m) * A ^ m
  let Tfun : ℂ → ℂ := fun u => Tpoly.eval u
  let b : ℕ → ℂ := fun m =>
    ∑ j ∈ Finset.range (m + 1), c j * (P m ^ j).coeff m
  have hspos : 0 < s := by
    dsimp [s]
    exact div_pos S.stateRadius_positive (by norm_num)
  have hssmall : s < S.stateRadius := by dsimp [s]; linarith [S.stateRadius_positive]
  have hfanalytic : AnalyticOnNhd ℂ f (Metric.ball 0 S.stateRadius) := by
    simpa [f] using formalField_analyticOn S hρS hηS hY
  have hfd : DifferentiableOn ℂ f (Metric.ball 0 S.stateRadius) := hfanalytic.differentiableOn
  have hcBound : ∀ m, ‖c m‖ ≤ S.field.bound / s ^ m := by
    intro m
    simpa [c, f, s] using formalField_taylor_coeff_bound S hρS hηS hY m
  have hd0 : d 0 = 0 := by simp [d, ha0]
  have hgcont : Continuous g := by fun_prop
  have hgOpen : IsOpen {r : ℝ | g r < s} := isOpen_lt hgcont continuous_const
  have hg0 : g 0 = 0 := by
    dsimp [g]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      simp [hd0]
    · have hpos : 0 < i := Nat.pos_of_ne_zero hi0
      have hpow : (0 : ℝ) ^ i = 0 := zero_pow (Nat.ne_of_gt hpos)
      rw [hpow]
      exact mul_zero _
  have hgAt : ({r : ℝ | g r < s} : Set ℝ) ∈ 𝓝 0 := by
    apply hgOpen.mem_nhds
    simpa [hg0] using hspos
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hgAt
  let r : ℝ := δ / 2
  have hrpos : 0 < r := by dsimp [r]; linarith
  have hrδ : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrpos]
    dsimp [r]
    linarith
  have hgr : g r < s := hδ hrδ
  have hdSummable : Summable (fun j => ‖d j‖ * r ^ j) :=
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) (by
      intro j hj
      have hjk : k < j := by
        have hnot : ¬ j < k + 1 := by simpa using hj
        omega
      simp [d, not_le_of_gt hjk])
  have hsmall : (∑' j, ‖d j‖ * r ^ j) < s := by
    calc
      (∑' j, ‖d j‖ * r ^ j) =
          ∑ j ∈ Finset.range (k + 1), ‖d j‖ * r ^ j := by
        apply tsum_eq_sum
        intro j hj
        have hjk : k < j := by
          have hnot : ¬ j < k + 1 := by simpa using hj
          omega
        simp [d, not_le_of_gt hjk]
      _ = g r := rfl
      _ < s := hgr
  have htaylor : ∀ z, ‖z‖ < S.stateRadius →
      HasSum (fun m => c m * z ^ m) (formalField S Y z) := by
    intro z hz
    have hzball : z ∈ Metric.ball 0 S.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have ht := Complex.hasSum_taylorSeries_on_ball hfd hzball
    simpa [c, f, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ht
  have hPval_eq (u : ℂ) : Pval u =
      ∑ i ∈ Finset.range (k + 1), a i * u ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := by simp only [Finset.mem_range] at hi; omega
    simp [d, hik]
  have hinner (u : ℂ) : (∑' j, d j * u ^ j) = Pval u := by
    calc
      (∑' j, d j * u ^ j) =
          ∑ j ∈ Finset.range (k + 1), d j * u ^ j := by
        apply tsum_eq_sum
        intro j hj
        have hjk : k < j := by
          have hnot : ¬ j < k + 1 := by simpa using hj
          omega
        simp [d, not_le_of_gt hjk]
      _ = Pval u := rfl
  have hPsmall (u : ℂ) (hu : ‖u‖ < r) : ‖Pval u‖ < s := by
    have hnorm : ‖Pval u‖ ≤ g r := by
      calc
        ‖Pval u‖ = ‖∑ i ∈ Finset.range (k + 1), d i * u ^ i‖ := rfl
        _ ≤ ∑ i ∈ Finset.range (k + 1), ‖d i * u ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range (k + 1), ‖d i‖ * ‖u‖ ^ i := by simp [norm_pow]
        _ ≤ ∑ i ∈ Finset.range (k + 1), ‖d i‖ * r ^ i := by
          apply Finset.sum_le_sum
          intro i hi
          gcongr
        _ = g r := rfl
    exact hnorm.trans_lt hgr
  have hP0 : Pval 0 = 0 := by
    dsimp [Pval]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i ≤ k := by simp only [Finset.mem_range] at hi; omega
    by_cases hi0 : i = 0
    · subst i
      simp [d, ha0]
    · have hpos : 0 < i := Nat.pos_of_ne_zero hi0
      have hzero : (0 : ℂ) ^ i = 0 := zero_pow (Nat.ne_of_gt hpos)
      simp [d, hik, hzero]
  have hPanalytic : AnalyticAt ℂ Pval 0 := by fun_prop
  have hf0 : AnalyticAt ℂ f (Pval 0) := by
    rw [hP0]
    exact hfanalytic 0 (by simpa [Metric.mem_ball] using S.stateRadius_positive)
  let G : ℂ → ℂ := fun u => formalField S Y (Pval u)
  have hGanalytic : AnalyticAt ℂ G 0 := by
    change AnalyticAt ℂ (f ∘ Pval) 0
    exact hf0.comp hPanalytic
  have hGeq : G = (fun h =>
      formalField S Y (∑ i ∈ Finset.range (k + 1), a i * h ^ i)) := by
    funext u
    simp only [G]
    rw [hPval_eq]
  have hAeval (u : ℂ) : A.eval u = Pval u := by
    change (Polynomial.evalRingHom u)
      (∑ i ∈ Finset.range (k + 1), C (d i) * X ^ i) = Pval u
    rw [map_sum]
    simp [Pval, Polynomial.evalRingHom]
  have hTval (u : ℂ) : Tfun u = ∑ m ∈ Finset.range (k + 1), c m * (Pval u) ^ m := by
    change (Polynomial.evalRingHom u)
      (∑ m ∈ Finset.range (k + 1), C (c m) * A ^ m) = _
    rw [map_sum]
    simp [Polynomial.evalRingHom, A, hAeval]
  have hTcoeff : Tpoly.coeff k = b k := by
    simp [Tpoly, A, b, P, Polynomial.coeff_C_mul]
  have hOuterSeries : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    have h0 := hfanalytic 0 (by simpa [Metric.mem_ball] using S.stateRadius_positive)
    simpa [c, f] using h0.hasFPowerSeriesAt
  have hOuterO :
      (fun v : ℂ => f v - ∑ m ∈ Finset.range (k + 1), c m * v ^ m) =O[𝓝 0]
        fun v => ‖v‖ ^ (k + 1) := by
    have h := hOuterSeries.isBigO_sub_partialSum_pow (k + 1)
    simpa [FormalMultilinearSeries.partialSum,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h
  have hPbig : (fun u : ℂ => Pval u) =O[𝓝 0] fun u => ‖u‖ := by
    let Cinner : ℝ := ∑ i ∈ Finset.range (k + 1), ‖d i‖
    refine (IsBigOWith.of_bound (c := Cinner) ?_).isBigO
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (ε := (1 : ℝ)) (by norm_num)] with u hu
    have huNorm : ‖u‖ ≤ 1 := by
      have hdist : dist u 0 < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      simpa [dist_eq_norm] using hdist.le
    have hsum : ‖Pval u‖ ≤ Cinner * ‖u‖ := by
      calc
        ‖Pval u‖ ≤ ∑ i ∈ Finset.range (k + 1), ‖d i‖ * ‖u‖ ^ i := by
          calc
            ‖Pval u‖ = ‖∑ i ∈ Finset.range (k + 1), d i * u ^ i‖ := rfl
            _ ≤ ∑ i ∈ Finset.range (k + 1), ‖d i * u ^ i‖ := norm_sum_le _ _
            _ = ∑ i ∈ Finset.range (k + 1), ‖d i‖ * ‖u‖ ^ i := by simp [norm_pow]
        _ ≤ ∑ i ∈ Finset.range (k + 1), ‖d i‖ * ‖u‖ := by
          apply Finset.sum_le_sum
          intro i hi
          by_cases hi0 : i = 0
          · subst i
            simp [hd0]
          · have hpos : 1 ≤ i := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hi0)
            have hpow : ‖u‖ ^ i ≤ ‖u‖ := by
              simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg u) huNorm hpos
            exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = Cinner * ‖u‖ := by
          simp [Cinner, Finset.sum_mul]
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)] using hsum
  have hPpow : (fun u : ℂ => ‖Pval u‖ ^ (k + 1)) =O[𝓝 0]
      fun u => ‖u‖ ^ (k + 1) := by
    simpa [Function.comp_def] using hPbig.norm_left.pow (k + 1)
  have hPcont : Tendsto Pval (𝓝 0) (𝓝 0) := by
    simpa [hP0] using hPanalytic.continuousAt.tendsto
  have hOuterComp : (fun u : ℂ => G u - Tfun u) =O[𝓝 0]
      fun u => ‖Pval u‖ ^ (k + 1) := by
    have h := hOuterO.comp_tendsto hPcont
    simpa [G, Tfun, hTval, Function.comp_def] using h
  have hDiffO : (fun u : ℂ => G u - Tfun u) =O[𝓝 0]
      fun u => ‖u‖ ^ (k + 1) := hOuterComp.trans hPpow
  have hGseries : HasFPowerSeriesAt G
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => iteratedDeriv n G 0 / (n.factorial : ℂ))) 0 := by
    simpa using hGanalytic.hasFPowerSeriesAt
  have hTseries := polynomial_eval_hasFPowerSeriesAt Tpoly
  have hDiffSeries := hGseries.sub hTseries
  let qDiff :=
    FormalMultilinearSeries.ofScalars ℂ
      (fun n => iteratedDeriv n G 0 / (n.factorial : ℂ)) -
        FormalMultilinearSeries.ofScalars ℂ Tpoly.coeff
  have hDiffSeries' : HasFPowerSeriesAt (fun u : ℂ => G u - Tfun u) qDiff 0 := by
    change HasFPowerSeriesAt (fun u : ℂ => G u - Tpoly.eval u) qDiff 0
    exact hDiffSeries
  have hqDiffEq : qDiff = FormalMultilinearSeries.ofScalars ℂ
      (fun m => iteratedDeriv m G 0 / (m.factorial : ℂ) - Tpoly.coeff m) := by
    dsimp [qDiff]
    exact (FormalMultilinearSeries.ofScalars_sub
      ℂ (fun m => iteratedDeriv m G 0 / (m.factorial : ℂ)) Tpoly.coeff).symm
  have hdiagDiff (n : ℕ) (u : ℂ) : qDiff n (fun _ : Fin n => u) =
      qDiff.coeff n * u ^ n := by
    rw [hqDiffEq]
    simp [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  have hcoeffDiff := formal_coeff_zero_of_high_order hDiffSeries' hdiagDiff hDiffO k le_rfl
  have hTaylorCoeff : iteratedDeriv k G 0 / (k.factorial : ℂ) = Tpoly.coeff k := by
    have hzero :
        iteratedDeriv k G 0 / (k.factorial : ℂ) - Tpoly.coeff k = 0 := by
      rw [hqDiffEq] at hcoeffDiff
      simpa [FormalMultilinearSeries.coeff_ofScalars] using hcoeffDiff
    exact sub_eq_zero.mp hzero
  have hbDerivative : b k =
      iteratedDeriv k (fun h =>
        formalField S Y (∑ i ∈ Finset.range (k + 1), a i * h ^ i)) 0 /
          (k.factorial : ℂ) := by
    calc
      b k = Tpoly.coeff k := hTcoeff.symm
      _ = iteratedDeriv k (fun h =>
          formalField S Y (∑ i ∈ Finset.range (k + 1), a i * h ^ i)) 0 /
            (k.factorial : ℂ) := by rw [← hGeq]; exact hTaylorCoeff.symm
  have hQcoeff (j : ℕ) : Q.coeff j = if j ≤ k then M j else 0 := by
    simp [Q]
  have hPcoeff (m j : ℕ) : (P m).coeff j = if j ≤ m then d j else 0 := by
    simp [P]
  have hMnonneg (j : ℕ) (hjk : j ≤ k) : 0 ≤ M j := by
    have := haM j hjk
    exact (norm_nonneg (a j)).trans this
  have hQnonneg : ∀ j, 0 ≤ Q.coeff j := by
    intro j
    rw [hQcoeff]
    split_ifs with hj
    · exact hMnonneg j hj
    · simp
  have hPdom : ∀ j, ‖(P k).coeff j‖ ≤ Q.coeff j := by
    intro j
    rw [hPcoeff, hQcoeff]
    by_cases hjk : j ≤ k
    · rw [if_pos hjk, if_pos hjk]
      have hdj : d j = a j := by simp [d, hjk]
      rw [hdj]
      exact haM j hjk
    · rw [if_neg hjk, if_neg hjk]
      simp
  have hCoeffDom (m : ℕ) :
      ‖((P k) ^ m).coeff k‖ ≤ (Q ^ m).coeff k :=
    poly_majorant_facts.1 (P k) Q hPdom m k
  have hresult :
      ‖iteratedDeriv k (fun h => formalField S Y
          (∑ i ∈ Finset.range (k + 1), a i * h ^ i)) 0 / (k.factorial : ℂ)‖ ≤
        ∑ m ∈ Finset.range (k + 1), S.field.bound / s ^ m * (Q ^ m).coeff k := by
   calc
    ‖iteratedDeriv k (fun h => formalField S Y
        (∑ i ∈ Finset.range (k + 1), a i * h ^ i)) 0 / (k.factorial : ℂ)‖ = ‖b k‖ := by
      rw [hbDerivative]
    _ = ‖∑ m ∈ Finset.range (k + 1), c m * ((P k) ^ m).coeff k‖ := by rfl
    _ ≤ ∑ m ∈ Finset.range (k + 1), ‖c m * ((P k) ^ m).coeff k‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (k + 1), S.field.bound / s ^ m * (Q ^ m).coeff k := by
      apply Finset.sum_le_sum
      intro m hm
      calc
        ‖c m * ((P k) ^ m).coeff k‖ = ‖c m‖ * ‖((P k) ^ m).coeff k‖ := norm_mul _ _
        _ ≤ (S.field.bound / s ^ m) * (Q ^ m).coeff k :=
          mul_le_mul (hcBound m) (hCoeffDom m) (norm_nonneg _) (by
            exact div_nonneg (le_of_lt S.field.bound_positive) (pow_nonneg hspos.le _))
  simpa [Q, s] using hresult

end Hilbert16.AdditiveA
