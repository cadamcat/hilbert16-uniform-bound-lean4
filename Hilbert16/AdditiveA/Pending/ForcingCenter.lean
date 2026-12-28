import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.Pending.CompositionCoeff
import Hilbert16.AdditiveA.Pending.PolyMajorant
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # Majorant of the formal forcing around a nonzero state -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Polynomial
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. As for `formal_forcing_bound`, now expanding around `v₀ = a 0`:
`v ↦ formalField S Y v` is analytic on `‖v‖ < S.stateRadius` (`S.field.analytic` with
`formalFieldArgs`, domain by `S.larger_room`) and bounded by `S.field.bound`; the closed disk
of radius `s = S.stateRadius / 2` about `v₀` (`‖v₀‖ ≤ S.stateRadius / 4`) lies inside, so
`formalField S Y (v₀ + y) = ∑ c_m y ^ m` there with `‖c_m‖ ≤ bound / s ^ m` (Cauchy). Apply
`hasSum_comp_coeff` to the inner polynomial `y (h) = ∑_{1 ≤ i ≤ k} a i h ^ i`
(`d 0 = 0`, `d i = a i` for `1 ≤ i ≤ k`, else `0`): the `k`-th Taylor coefficient at `h = 0` of
`formalField S Y (∑_{i ≤ k} a i h ^ i)` is `∑_{m ≤ k} c_m (P_k ^ m).coeff k` with
`P_k = ∑_{1 ≤ i ≤ k} C (a i) X ^ i`; bound each `(P_k ^ m).coeff k` by the majorant
polynomial (`poly_majorant_facts`), whose constant coefficient is `0`. -/
/-- The `k`-th forcing coefficient along a state polynomial with constant term
`a 0` (of norm at most a quarter of the state radius) and higher coefficients
bounded by `M i` is bounded by the Cauchy majorant of the field about `a 0`
composed with the majorant polynomial without constant term. -/
theorem formal_forcing_bound_center (S : AdditiveASpec) {ρ η : ℝ} (hρS : ρ ≤ S.profileRadius)
    (hηS : η ≤ S.parameterRadius) (k : ℕ) {a : ℕ → ℂ} {M : ℕ → ℝ}
    (ha0 : ‖a 0‖ ≤ S.stateRadius / 4) (haM : ∀ i ≤ k, 1 ≤ i → ‖a i‖ ≤ M i)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) :
    ‖iteratedDeriv k (fun h => formalField S Y (∑ i ∈ Finset.range (k + 1), a i * h ^ i)) 0 /
        (k.factorial : ℂ)‖ ≤
      ∑ m ∈ Finset.range (k + 1), S.field.bound / (S.stateRadius / 2) ^ m *
        ((∑ i ∈ Finset.range (k + 1), C (if i = 0 then 0 else M i) * X ^ i) ^ m).coeff k := by
  classical
  let s : ℝ := S.stateRadius / 2
  have hSpos : 0 < S.stateRadius := S.stateRadius_positive
  have hs : 0 < s := by dsimp [s]; positivity
  have ha0lt : ‖a 0‖ < S.stateRadius := by linarith [ha0]
  let X' : ComplexSpace (S.slow.count + 1) := fun i =>
    Y (Fin.castAdd S.ordinaryDimension i)
  let X0 : ComplexSpace S.slow.count := fun i =>
    Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let η : ComplexSpace S.ordinaryDimension := fun i =>
    Y (Fin.natAdd (S.slow.count + 1) i)
  have hXle : ‖X0‖ ≤ ‖X'‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      norm_le_pi_norm X' (Fin.castAdd 1 i)
  have hX : ‖X0‖ < S.profileRadius := hXle.trans_lt (hY.1.trans_le hρS)
  have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := hY.2.trans_le hηS
  have hdom (v : ℂ) (hv : ‖v‖ < S.stateRadius) :
      formalFieldArgs S Y v ∈ S.field.domain := by
    simpa [formalFieldArgs, X0, η] using S.larger_room X0 v η hX hv hη

  let g : ℂ → ℂ := fun y => formalField S Y (a 0 + y)
  have hstate (y : ℂ) (hy : y ∈ Metric.closedBall 0 s) :
      ‖a 0 + y‖ < S.stateRadius := by
    have hy' : ‖y‖ ≤ s := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    calc
      ‖a 0 + y‖ ≤ ‖a 0‖ + ‖y‖ := norm_add_le _ _
      _ ≤ S.stateRadius / 4 + s := add_le_add ha0 hy'
      _ < S.stateRadius := by dsimp [s]; linarith
  have hgan : AnalyticOnNhd ℂ g (Metric.closedBall 0 s) := by
    intro y hy
    have hArgs : AnalyticAt ℂ (formalFieldArgs S Y) (a 0 + y) := by
      apply AnalyticAt.pi
      intro i
      induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i =>
            simpa [formalFieldArgs] using
              (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => Y
                (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))) (a 0 + y))
        | right i =>
            have hid : AnalyticAt ℂ (fun x : ℂ => x) (a 0 + y) := by
              convert analyticAt_id using 1 <;> rfl
            simpa [formalFieldArgs, Fin.append] using hid
      | right i =>
          simpa [formalFieldArgs] using
            (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => Y
              (Fin.natAdd (S.slow.count + 1) i)) (a 0 + y))
    have hfield := S.field.analytic _ (hdom (a 0 + y) (hstate y hy))
    have hcomp := (hfield.comp hArgs).comp (analyticAt_const.add analyticAt_id)
    simpa [g, formalField, Function.comp_def] using hcomp
  have hdiff : DifferentiableOn ℂ g (Metric.closedBall 0 s) := hgan.differentiableOn
  let sN : NNReal := ⟨s, hs.le⟩
  have hsN : 0 < sN := by exact_mod_cast hs
  have hTaylor : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 (sN : ℝ)) 0 sN :=
    hdiff.hasFPowerSeriesOnBall (R := sN) hsN
  let c : ℕ → ℂ := fun m => (cauchyPowerSeries g 0 (sN : ℝ) m) (fun _ => (1 : ℂ))
  have hcircle (θ : ℝ) : circleMap (0 : ℂ) (sN : ℝ) θ ∈ Metric.closedBall 0 s := by
    have hnorm : ‖circleMap (0 : ℂ) (sN : ℝ) θ‖ = s := by
      rw [norm_circleMap_zero, show (sN : ℝ) = s by rfl, abs_of_pos hs]
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]
  have hboundDisk (y : ℂ) (hy : y ∈ Metric.closedBall 0 s) : ‖g y‖ ≤ S.field.bound := by
    simpa [g, formalField] using
      S.field.bounded (formalFieldArgs S Y (a 0 + y)) (hdom (a 0 + y) (hstate y hy))
  have hcont : Continuous (fun θ : ℝ => g (circleMap 0 (sN : ℝ) θ)) :=
    hdiff.continuousOn.comp_continuous (continuous_circleMap 0 (sN : ℝ)) hcircle
  have hInt : ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 (sN : ℝ) θ)‖ ≤
      2 * Real.pi * S.field.bound := by
    have hIntFun : IntervalIntegrable
        (fun θ : ℝ => ‖g (circleMap 0 (sN : ℝ) θ)‖) MeasureTheory.volume 0 (2 * Real.pi) :=
      hcont.norm.intervalIntegrable 0 (2 * Real.pi)
    have hIntConst : IntervalIntegrable (fun _ : ℝ => S.field.bound) MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have h := intervalIntegral.integral_mono_on Real.two_pi_pos.le hIntFun hIntConst
      (fun θ _ => hboundDisk _ (hcircle θ))
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  have hAvg : (2 * Real.pi)⁻¹ *
      ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 (sN : ℝ) θ)‖ ≤ S.field.bound := by
    calc
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * S.field.bound) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = S.field.bound := by field_simp [ne_of_gt Real.two_pi_pos]
  have hcBound (m : ℕ) : ‖c m‖ ≤ S.field.bound / s ^ m := by
    have hEval : ‖c m‖ ≤ ‖cauchyPowerSeries g 0 (sN : ℝ) m‖ := by
      calc
        ‖c m‖ = ‖(cauchyPowerSeries g 0 (sN : ℝ) m) (fun _ => (1 : ℂ))‖ := rfl
        _ ≤ ‖cauchyPowerSeries g 0 (sN : ℝ) m‖ *
              ∏ i : Fin m, ‖(1 : ℂ)‖ := (cauchyPowerSeries g 0 (sN : ℝ) m).le_opNorm _
        _ = ‖cauchyPowerSeries g 0 (sN : ℝ) m‖ := by simp
    calc
      ‖c m‖ ≤ ‖cauchyPowerSeries g 0 (sN : ℝ) m‖ := hEval
      _ ≤ ((2 * Real.pi)⁻¹ *
          ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 (sN : ℝ) θ)‖) *
            |(sN : ℝ)|⁻¹ ^ m := norm_cauchyPowerSeries_le g 0 (sN : ℝ) m
      _ ≤ S.field.bound * |(sN : ℝ)|⁻¹ ^ m :=
        mul_le_mul_of_nonneg_right hAvg (pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) m)
      _ = S.field.bound / s ^ m := by
        rw [show (sN : ℝ) = s by rfl, abs_of_pos hs, inv_pow, ← div_eq_mul_inv]

  have hOuterHasSum (y : ℂ) (hy : ‖y‖ < s) :
      HasSum (fun m => c m * y ^ m) (g y) := by
    have hyE : y ∈ Metric.eball (0 : ℂ) (sN : ENNReal) := by
      rw [Metric.eball_coe, mem_ball_zero_iff]
      exact hy
    have hterm (m : ℕ) :
        (cauchyPowerSeries g 0 (sN : ℝ) m) (fun _ => y) = c m * y ^ m := by
      have hh := (cauchyPowerSeries g 0 (sN : ℝ) m).map_smul_univ
        (fun _ : Fin m => y) (fun _ => (1 : ℂ))
      calc
        (cauchyPowerSeries g 0 (sN : ℝ) m) (fun _ => y) =
            (∏ i : Fin m, y) • (cauchyPowerSeries g 0 (sN : ℝ) m) (fun _ => (1 : ℂ)) := by
          simpa only [smul_eq_mul, mul_one] using hh
        _ = c m * y ^ m := by
          simp [c, smul_eq_mul, Finset.prod_const, Finset.card_fin, mul_comm]
    simpa [g] using (hTaylor.hasSum hyE).congr_fun fun m => (hterm m).symm

  let d : ℕ → ℂ := fun i => if i = 0 then 0 else if i ≤ k then a i else 0
  have hd0 : d 0 = 0 := by simp [d]
  have hdOutside (j : ℕ) (hj : j ∉ Finset.range (k + 1)) : d j = 0 := by
    have hj0 : j ≠ 0 := by
      intro h
      subst j
      exact hj (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    have hjle : ¬ j ≤ k := by
      intro h
      exact hj (Finset.mem_range.mpr (by omega))
    simp [d, hj0, hjle]
  have hdSummable (r : ℝ) : Summable (fun j => ‖d j‖ * r ^ j) :=
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj => by
      simp [hdOutside j hj]
  let A : ℝ := ∑ j ∈ Finset.range (k + 1), ‖d j‖
  have hA : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro j hj
    exact norm_nonneg _
  let r : ℝ := min 1 (s / (A + 1))
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min zero_lt_one (div_pos hs (by linarith))
  have hrle1 : r ≤ 1 := min_le_left _ _
  have hrleA : r ≤ s / (A + 1) := min_le_right _ _
  have hdsum (u : ℂ) :
      (∑' j, d j * u ^ j) = ∑ j ∈ Finset.range (k + 1), d j * u ^ j :=
    tsum_eq_sum (s := Finset.range (k + 1)) fun j hj => by simp [hdOutside j hj]
  have hnormsum : (∑' j, ‖d j‖ * r ^ j) ≤ A * r := by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun j hj => by simp [hdOutside j hj])]
    calc
      (∑ j ∈ Finset.range (k + 1), ‖d j‖ * r ^ j) ≤
          ∑ j ∈ Finset.range (k + 1), ‖d j‖ * r := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases hj0 : j = 0
        · simp [hj0, d]
        · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
          have hp : r ^ j ≤ r := by
            cases j with
            | zero => omega
            | succ n =>
                rw [pow_succ]
                calc
                  r ^ n * r ≤ 1 * r :=
                    mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hrle1) hr.le
                  _ = r := one_mul _
          exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = A * r := by
        rw [Finset.sum_mul]
  have hsmall : (∑' j, ‖d j‖ * r ^ j) < s := by
    calc
      (∑' j, ‖d j‖ * r ^ j) ≤ A * r := hnormsum
      _ ≤ A * (s / (A + 1)) := mul_le_mul_of_nonneg_left hrleA hA
      _ = s * (A / (A + 1)) := by ring
      _ < s := by
        have hfrac : A / (A + 1) < 1 := by
          rw [div_lt_one (by linarith : 0 < A + 1)]
          linarith
        calc
          s * (A / (A + 1)) < s * 1 := mul_lt_mul_of_pos_left hfrac hs
          _ = s := by ring

  have hdecomp (f : ℕ → ℂ) :
      (∑ j ∈ Finset.range (k + 1), f j) = f 0 + ∑ j ∈ Finset.Ico 1 (k + 1), f j := by
    have hs' : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hs', Finset.sum_insert]
    simp
  let F : ℂ → ℂ := fun h =>
    formalField S Y (∑ i ∈ Finset.range (k + 1), a i * h ^ i)
  let b : ℕ → ℂ := fun n =>
    ∑ m ∈ Finset.range (n + 1), c m *
      ((∑ j ∈ Finset.range (n + 1), Polynomial.C (d j) * Polynomial.X ^ j) ^ m).coeff n
  have hpath (u : ℂ) : a 0 + (∑' j, d j * u ^ j) =
      ∑ i ∈ Finset.range (k + 1), a i * u ^ i := by
    have hpos : ∑ j ∈ Finset.Ico 1 (k + 1), d j * u ^ j =
        ∑ j ∈ Finset.Ico 1 (k + 1), a j * u ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjmem := Finset.mem_Ico.mp hj
      have hjle : j ≤ k := by omega
      simp [d, Nat.ne_of_gt (by omega : 0 < j), hjle]
    rw [hdsum u, hdecomp (fun j => d j * u ^ j), hpos,
      hdecomp (fun j => a j * u ^ j)]
    simp [hd0]
  have hcompSeries (u : ℂ) (hu : ‖u‖ < r) : HasSum (fun n => b n * u ^ n) (F u) := by
    let D : ℂ := ∑' j, d j * u ^ j
    have hTermBound (j : ℕ) : ‖d j * u ^ j‖ ≤ ‖d j‖ * r ^ j := by
      rw [norm_mul, norm_pow]
      gcongr
    have hDsum : HasSum (fun j => d j * u ^ j) D := by
      simpa [D] using ((hdSummable r).of_norm_bounded hTermBound).hasSum
    have hMajor : HasSum (fun j => ‖d j‖ * r ^ j) (∑' j, ‖d j‖ * r ^ j) :=
      (hdSummable r).hasSum
    have hDnorm : ‖D‖ ≤ ∑' j, ‖d j‖ * r ^ j :=
      hDsum.norm_le_of_bounded hMajor hTermBound
    have hDlt : ‖D‖ < s := hDnorm.trans_lt hsmall
    have houter := hOuterHasSum D hDlt
    have hcomp := hasSum_comp_coeff (d := d) (c := c) hr hd0 (hdSummable r) hsmall
      hcBound u hu
    have hvalue : (∑' m, c m * (∑' j, d j * u ^ j) ^ m) = g D := by
      simpa [D] using houter.tsum_eq
    have hcomp' : HasSum (fun n => b n * u ^ n) (g D) := by
      rw [hvalue] at hcomp
      simpa [b] using hcomp
    have hpath' : g D = F u := by
      simp [F, g, D, hpath u]
    rw [hpath'] at hcomp'
    exact hcomp'

  have htruncCoeff (f : ℕ → ℂ) (N j : ℕ) :
      (∑ i ∈ Finset.range (N + 1), Polynomial.C (f i) * Polynomial.X ^ i).coeff j =
        if j ≤ N then f j else 0 := by
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hj : j < N + 1
    · have hj' : j ≤ N := by omega
      simp [hj, hj']
    · have hj' : ¬ j ≤ N := by omega
      simp [hj, hj']
  let P : ℕ → Polynomial ℂ := fun N =>
    ∑ i ∈ Finset.range (N + 1), Polynomial.C (d i) * Polynomial.X ^ i
  let Q : Polynomial ℝ :=
    ∑ i ∈ Finset.range (k + 1), Polynomial.C (if i = 0 then 0 else M i) * Polynomial.X ^ i
  have hQcoeff (j : ℕ) : Q.coeff j =
      if j ≤ k then (if j = 0 then 0 else M j) else 0 := by
    simpa [Q] using htruncCoeff (fun i => if i = 0 then 0 else M i) k j
  have hQnonneg : ∀ j, 0 ≤ Q.coeff j := by
    intro j
    rw [hQcoeff]
    by_cases hjk : j ≤ k
    · rw [if_pos hjk]
      by_cases hj0 : j = 0
      · simp [hj0]
      · rw [if_neg hj0]
        have hMj := haM j hjk (Nat.one_le_iff_ne_zero.mpr hj0)
        exact (norm_nonneg (a j)).trans hMj
    · simp [hjk]
  have hPcoeff (N j : ℕ) : (P N).coeff j = if j ≤ N then d j else 0 := by
    simpa [P] using htruncCoeff d N j
  have hPmajor (m : ℕ) (hm : m ≤ k) : ∀ j, ‖(P m).coeff j‖ ≤ Q.coeff j := by
    intro j
    rw [hPcoeff, hQcoeff]
    by_cases hjm : j ≤ m
    · rw [if_pos hjm, if_pos (hjm.trans hm)]
      by_cases hj0 : j = 0
      · simp [hj0, d]
      · have hdj : d j = a j := by simp [d, hj0, hjm.trans hm]
        rw [hdj]
        have hMj := haM j (hjm.trans hm) (Nat.one_le_iff_ne_zero.mpr hj0)
        simpa [hj0] using hMj
    · rw [if_neg hjm]
      have hq := hQnonneg j
      rw [hQcoeff] at hq
      simpa using hq
  have hPpow (m : ℕ) :
      ‖((P k) ^ m).coeff k‖ ≤ (Q ^ m).coeff k :=
    poly_majorant_facts.1 (P k) Q (hPmajor k le_rfl) m k
  have hQpowNonneg (m j : ℕ) : 0 ≤ (Q ^ m).coeff j :=
    poly_majorant_facts.2.1 Q hQnonneg m j
  have hb : ‖b k‖ ≤
      ∑ m ∈ Finset.range (k + 1), S.field.bound / s ^ m * (Q ^ m).coeff k := by
    dsimp only [b]
    change ‖∑ m ∈ Finset.range (k + 1), c m * ((P k) ^ m).coeff k‖ ≤ _
    calc
      ‖∑ m ∈ Finset.range (k + 1), c m * ((P k) ^ m).coeff k‖ ≤
          ∑ m ∈ Finset.range (k + 1), ‖c m * ((P k) ^ m).coeff k‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (k + 1), S.field.bound / s ^ m * (Q ^ m).coeff k := by
        apply Finset.sum_le_sum
        intro m hm
        calc
          ‖c m * ((P k) ^ m).coeff k‖ = ‖c m‖ * ‖((P k) ^ m).coeff k‖ := norm_mul _ _
          _ ≤ (S.field.bound / s ^ m) * (Q ^ m).coeff k :=
            mul_le_mul (hcBound m) (hPpow m) (norm_nonneg _) (div_nonneg
              S.field.bound_positive.le (pow_nonneg hs.le m))

  have hcoeff : iteratedDeriv k F 0 / (k.factorial : ℂ) = b k := by
    let t : ℝ := r / 2
    have ht : 0 < t := by dsimp [t]; linarith
    have htr : t < r := by dsimp [t]; linarith
    let tN : NNReal := ⟨t, ht.le⟩
    have htN : (tN : ℝ) = t := rfl
    have htsum := hcompSeries (t : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact htr)
    have hbsum' : Summable (fun n => ‖b n‖ * t ^ n) := by
      simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le] using htsum.summable.norm
    have hbsum : Summable (fun n => ‖b n‖ * (tN : ℝ) ^ n) := by
      simpa only [htN] using hbsum'
    let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ b
    have hrad : (tN : ENNReal) ≤ q.radius := by
      apply q.le_radius_of_summable_norm
      simpa [q, FormalMultilinearSeries.ofScalars_norm, tN] using hbsum
    have hradpos : 0 < q.radius := (ENNReal.coe_pos.2 ht).trans_le hrad
    have hTaylorF : HasFPowerSeriesOnBall F q 0 (tN : ENNReal) := {
      r_le := hrad
      r_pos := ENNReal.coe_pos.2 ht
      hasSum {y} hy := by
        rw [Metric.eball_coe, mem_ball_zero_iff] at hy
        have hy' : ‖y‖ < r := by exact hy.trans htr
        have hsum := hcompSeries y hy'
        simpa [q, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum
    }
    have hfact := hTaylorF.factorial_smul (1 : ℂ) k
    have hderiv : iteratedDeriv k F 0 = (k.factorial : ℂ) * b k := by
      simpa [q, FormalMultilinearSeries.ofScalars_apply_eq,
        iteratedDeriv_eq_iteratedFDeriv] using hfact.symm
    rw [hderiv]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]

  change ‖iteratedDeriv k F 0 / (k.factorial : ℂ)‖ ≤ _
  rw [hcoeff]
  simpa [Q, s] using hb

end Hilbert16.AdditiveA
