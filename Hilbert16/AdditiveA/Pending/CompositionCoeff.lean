import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.TaylorSeries
/-! # Taylor coefficients of a power series composed with a power series -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric Polynomial

private theorem formal_comp_coeff_eq_truncated_poly {d c : ℕ → ℂ} (hd0 : d 0 = 0) (m : ℕ) :
    ((FormalMultilinearSeries.ofScalars ℂ c).comp
        (FormalMultilinearSeries.ofScalars ℂ d)).coeff m =
      ∑ k ∈ Finset.range (m + 1),
        c k * ((∑ j ∈ Finset.range (m + 1), Polynomial.C (d j) * Polynomial.X ^ j) ^ k).coeff m := by
  classical
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ d
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let P : Polynomial ℂ := ∑ j ∈ Finset.range (m + 1), Polynomial.C (d j) * Polynomial.X ^ j
  let A : Polynomial ℂ := ∑ k ∈ Finset.range (m + 1), Polynomial.C (c k) * P ^ k
  let T : Finset (Σ n, Composition n) :=
    FormalMultilinearSeries.compPartialSumTarget 0 (m + 1) (m + 1)
  let B : Polynomial ℂ := ∑ i ∈ T,
    Polynomial.C ((q.compAlongComposition p i.2) (fun _ => (1 : ℂ))) * Polynomial.X ^ i.1
  have hdecomp (f : ℕ → ℂ) :
      (∑ j ∈ Finset.range (m + 1), f j) = f 0 + ∑ j ∈ Finset.Ico 1 (m + 1), f j := by
    have hs : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hs, Finset.sum_insert]
    simp
  have hinner (z : ℂ) :
      (∑ j ∈ Finset.Ico 1 (m + 1), p j (fun _ => z)) = P.eval z := by
    rw [show P.eval z = ∑ j ∈ Finset.range (m + 1), d j * z ^ j by
      simp [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]]
    rw [hdecomp (fun j => d j * z ^ j)]
    rw [hd0]
    simp only [zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hA (z : ℂ) :
      A.eval z = q.partialSum (m + 1) (∑ j ∈ Finset.Ico 1 (m + 1), p j (fun _ => z)) := by
    calc
      A.eval z = ∑ k ∈ Finset.range (m + 1), c k * (P.eval z) ^ k := by
        simp [A, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      _ = ∑ k ∈ Finset.range (m + 1),
          c k * (∑ j ∈ Finset.Ico 1 (m + 1), p j (fun _ => z)) ^ k := by rw [hinner z]
      _ = q.partialSum (m + 1) (∑ j ∈ Finset.Ico 1 (m + 1), p j (fun _ => z)) := by
        simp only [q, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
          smul_eq_mul]
  have hB (z : ℂ) :
      B.eval z = ∑ i ∈ T, (q.compAlongComposition p i.2) (fun _ => z) := by
    simp only [B, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hh := (q.compAlongComposition p i.2).map_smul_univ
      (fun _ : Fin i.1 => z) (fun _ => (1 : ℂ))
    simpa [smul_eq_mul, Finset.prod_const, Finset.card_fin, mul_comm] using hh.symm
  have hpoly : A = B := Polynomial.funext fun z => by
    rw [hA z, hB z]
    exact q.comp_partialSum p (m + 1) (m + 1) z
  have hmem (c' : Composition m) : (⟨m, c'⟩ : Σ n, Composition n) ∈ T := by
    simp only [T, FormalMultilinearSeries.mem_compPartialSumTarget_iff]
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · exact lt_of_le_of_lt c'.length_le (Nat.lt_succ_self m)
    · intro i
      exact Nat.lt_succ_of_le (c'.blocksFun_le i)
  have hfilter : T.filter (fun i => i.1 = m) =
      Finset.univ.image (fun c' : Composition m => (⟨m, c'⟩ : Σ n, Composition n)) := by
    ext i
    rcases i with ⟨n, c'⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hn⟩
      subst n
      exact ⟨c', rfl⟩
    · rintro ⟨c'', hEq⟩
      cases hEq
      exact ⟨hmem c'', rfl⟩
  have hBcoeff : B.coeff m = (q.comp p).coeff m := by
    change (∑ i ∈ T,
      Polynomial.C ((q.compAlongComposition p i.2) (fun _ => (1 : ℂ))) * Polynomial.X ^ i.1).coeff m = _
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [← Finset.sum_filter]
    have hfilter' : T.filter (fun i => m = i.1) =
        Finset.univ.image (fun c' : Composition m => (⟨m, c'⟩ : Σ n, Composition n)) := by
      simpa [eq_comm] using hfilter
    rw [hfilter', Finset.sum_image]
    · change (∑ c' : Composition m,
        (q.compAlongComposition p c') (fun _ => (1 : ℂ))) = (q.comp p m) (fun _ => (1 : ℂ))
      simp only [FormalMultilinearSeries.comp, sum_apply]
    · intro a ha b hb hab
      cases hab
      rfl
  have hAcoeff : A.coeff m =
      ∑ k ∈ Finset.range (m + 1),
        c k * ((∑ j ∈ Finset.range (m + 1), Polynomial.C (d j) * Polynomial.X ^ j) ^ k).coeff m := by
    simp [A, P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  change (q.comp p).coeff m = _
  rw [← hBcoeff, ← hpoly]
  exact hAcoeff

/- Proof sketch. Put `D u := Σ' j, d j * u ^ j` and `f u := Σ' k, c k * D u ^ k` on `ball 0 r`
(`‖D u‖ ≤ Σ ‖d j‖ r ^ j < ρ`, so the outer series converges absolutely). Both sides are analytic
on the ball (`f` is a uniform limit of polynomials in `D`; the right side is a power series:
its coefficient `b m := Σ_{k ≤ m} c k [P_m ^ k]_m` with `P_m := Σ_{j ≤ m} C (d j) X ^ j` is
bounded by `[P̃ ^ k]`-majorants, summable against `r' ^ m` for some `r' > ‖u‖`). So it suffices
to compare Taylor coefficients at `0`. For fixed `m`: `D - P_m = O (u ^ (m+1))` and `D, P_m = O (u)`
(`d 0 = 0`), hence `D ^ k - P_m ^ k = O (u ^ (m+k))` and `Σ_{k > m} c k D ^ k = O (u ^ (m+1))`;
so `f - Σ_{k ≤ m} c k P_m ^ k = O (u ^ (m+1))` near `0`, whose Taylor coefficients of order `≤ m`
vanish (Cauchy estimate on small circles). The `m`-th Taylor coefficient of the polynomial
`Σ_{k ≤ m} c k P_m ^ k` is its `m`-th coefficient. Alternatively use `HasFPowerSeriesAt.comp`
and identify the coefficients of `FormalMultilinearSeries.comp` for scalar series. -/
/-- The composition of a convergent power series without constant term with a power series of
positive radius has, on a small disk, the power series whose `m`-th coefficient is
`Σ_{k ≤ m} c_k [P_m ^ k]_m`, with `P_m` the truncation of the inner series at degree `m`. -/
theorem hasSum_comp_coeff {d c : ℕ → ℂ} {r ρ C : ℝ} (hr : 0 < r) (hd0 : d 0 = 0)
    (hd : Summable (fun j => ‖d j‖ * r ^ j)) (hsmall : ∑' j, ‖d j‖ * r ^ j < ρ)
    (hc : ∀ k, ‖c k‖ ≤ C / ρ ^ k) (u : ℂ) (hu : ‖u‖ < r) :
    HasSum (fun m => (∑ k ∈ Finset.range (m + 1),
        c k * ((∑ j ∈ Finset.range (m + 1), Polynomial.C (d j) * Polynomial.X ^ j) ^ k).coeff m) *
          u ^ m)
      (∑' k, c k * (∑' j, d j * u ^ j) ^ k) := by
  classical
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ d
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let S : ℝ := ∑' j, ‖d j‖ * r ^ j
  have hSnonneg : 0 ≤ S := tsum_nonneg fun j => by positivity
  have hρ : 0 < ρ := lt_of_le_of_lt hSnonneg (by simpa [S] using hsmall)
  obtain ⟨t, hSt, htρ⟩ := exists_between (by simpa [S] using hsmall)
  have htpos : 0 < t := lt_of_le_of_lt hSnonneg hSt
  have hCnonneg : 0 ≤ C := by
    have h0 := hc 0
    exact (norm_nonneg (c 0)).trans (by simpa using h0)
  have hratio0 : 0 ≤ t / ρ := div_nonneg htpos.le hρ.le
  have hratio1 : t / ρ < 1 := (div_lt_one hρ).2 htρ
  have hgeom : Summable (fun k : ℕ => C * (t / ρ) ^ k) :=
    (summable_geometric_of_lt_one hratio0 hratio1).mul_left C
  have hcBound (k : ℕ) : ‖q k‖ * t ^ k ≤ C * (t / ρ) ^ k := by
    calc
      ‖q k‖ * t ^ k = ‖c k‖ * t ^ k := by simp [q]
      _ ≤ (C / ρ ^ k) * t ^ k := mul_le_mul_of_nonneg_right (hc k) (pow_nonneg htpos.le _)
      _ = C * (t / ρ) ^ k := by
        rw [div_pow]
        field_simp [ne_of_gt hρ]
  have hqNormSummable : Summable (fun k : ℕ => ‖q k‖ * t ^ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg htpos.le _))
      hcBound hgeom
  let rN : NNReal := ⟨r, hr.le⟩
  let tN : NNReal := ⟨t, htpos.le⟩
  have hrNreal : (rN : ℝ) = r := NNReal.coe_mk r hr.le
  have htNreal : (tN : ℝ) = t := NNReal.coe_mk t htpos.le
  have hpRadius : (rN : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, hrNreal] using hd
  have hqRadius : (tN : ENNReal) ≤ q.radius := by
    apply q.le_radius_of_summable_norm
    simpa only [htNreal] using hqNormSummable
  have hpPos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.2 hr) hpRadius
  have hqPos : 0 < q.radius := lt_of_lt_of_le (ENNReal.coe_pos.2 htpos) hqRadius
  let D : ℂ → ℂ := p.sum
  let G : ℂ → ℂ := q.sum
  let F : ℂ → ℂ := G ∘ D
  have hDsum (z : ℂ) : D z = ∑' j, d j * z ^ j := by
    simpa [D, p, FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using
      FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) d z
  have hGsum (z : ℂ) : G z = ∑' k, c k * z ^ k := by
    simpa [G, q, FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using
      FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) c z
  have hD0 : D 0 = 0 := by
    rw [hDsum 0]
    rw [tsum_eq_single 0]
    · simp [hd0]
    · intro j hj
      simp [zero_pow (Nat.ne_of_gt (Nat.pos_of_ne_zero hj))]
  have hpBall : HasFPowerSeriesOnBall D p 0 p.radius := by
    simpa [D] using p.hasFPowerSeriesOnBall hpPos
  have hqBall : HasFPowerSeriesOnBall G q 0 q.radius := by
    simpa [G] using q.hasFPowerSeriesOnBall hqPos
  have hqAtD : HasFPowerSeriesAt G q (D 0) := by
    simpa [hD0] using hqBall.hasFPowerSeriesAt
  have hcompAt : HasFPowerSeriesAt F (q.comp p) 0 := by
    simpa [F] using hqAtD.comp hpBall.hasFPowerSeriesAt
  obtain ⟨R, hUR, hRr⟩ := exists_between hu
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg u) hUR
  let Rn : NNReal := ⟨R, hRpos.le⟩
  have hRnreal : (Rn : ℝ) = R := NNReal.coe_mk R hRpos.le
  have hClosedInner : Metric.closedBall (0 : ℂ) (Rn : ℝ) ⊆ Metric.eball 0 p.radius := by
    intro z hz
    have hzle : ‖z‖ ≤ (Rn : ℝ) := by
      simpa [mem_closedBall_iff_norm, sub_zero] using hz
    have hzlt : ‖z‖ < r := by
      exact lt_of_le_of_lt (by simpa only [hRnreal] using hzle) hRr
    have hzInner : z ∈ Metric.eball 0 (rN : ENNReal) := by
      rw [Metric.eball_coe]
      exact mem_ball_iff_norm.mpr (by simpa only [sub_zero, hrNreal] using hzlt)
    exact (Metric.eball_subset_eball hpRadius) hzInner
  have hTermBound (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) (Rn : ℝ)) (j : ℕ) :
      ‖d j * z ^ j‖ ≤ ‖d j‖ * r ^ j := by
    have hzle : ‖z‖ ≤ r := by
      have hzR : ‖z‖ ≤ (Rn : ℝ) := by
        simpa [mem_closedBall_iff_norm, sub_zero] using hz
      exact le_trans (by simpa only [hRnreal] using hzR) hRr.le
    rw [norm_mul, norm_pow]
    gcongr
  have hMap : Set.MapsTo D (Metric.closedBall (0 : ℂ) (Rn : ℝ)) (Metric.eball 0 q.radius) := by
    intro z hz
    have hDSummable : Summable (fun j => d j * z ^ j) :=
      hd.of_norm_bounded (hTermBound z hz)
    have hDhas : HasSum (fun j => d j * z ^ j) (D z) := by
      rw [hDsum z]
      exact hDSummable.hasSum
    have hDnorm : ‖D z‖ ≤ S := by
      have hmajor : HasSum (fun j => ‖d j‖ * r ^ j) S := by
        simpa [S] using hd.hasSum
      exact hDhas.norm_le_of_bounded hmajor (hTermBound z hz)
    rw [mem_eball_zero_iff, enorm_eq_nnnorm]
    apply lt_of_lt_of_le ?_ hqRadius
    apply ENNReal.coe_lt_coe.mpr
    change ‖D z‖ < t
    exact lt_of_le_of_lt hDnorm hSt
  have hDanalytic : AnalyticOnNhd ℂ D (Metric.closedBall (0 : ℂ) (Rn : ℝ)) := by
    intro z hz
    change AnalyticAt ℂ p.sum z
    exact p.analyticOnNhd z (hClosedInner hz)
  have hGanalytic : AnalyticOnNhd ℂ G (Metric.eball 0 q.radius) := by
    intro z hz
    change AnalyticAt ℂ q.sum z
    exact q.analyticOnNhd z hz
  have hFanalytic : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) (Rn : ℝ)) := by
    simpa [F] using hGanalytic.comp hDanalytic hMap
  have hFDiff := hFanalytic.differentiableOn
  have hRnnPos : 0 < Rn := by exact_mod_cast hRpos
  have hTaylor := hFDiff.hasFPowerSeriesOnBall (R := Rn) hRnnPos
  have huEBall : u ∈ Metric.eball (0 : ℂ) (Rn : ENNReal) := by
    rw [Metric.eball_coe]
    exact mem_ball_iff_norm.mpr (by simpa only [sub_zero, hRnreal] using hUR)
  have hseriesEq : q.comp p = cauchyPowerSeries F 0 Rn :=
    hcompAt.eq_formalMultilinearSeries hTaylor.hasFPowerSeriesAt
  have hTaylorSum : HasSum
      (fun m => (cauchyPowerSeries F 0 Rn m) (fun _ => u)) (F u) := by
    simpa [F, Function.comp_apply] using hTaylor.hasSum huEBall
  have hcompSum : HasSum (fun m => (q.comp p m) (fun _ => u)) (F u) := by
    simpa only [← hseriesEq] using hTaylorSum
  have hterm (m : ℕ) : (q.comp p m) (fun _ => u) = (q.comp p).coeff m * u ^ m := by
    have hcoeff : (q.comp p m) (fun _ => (1 : ℂ)) = (q.comp p).coeff m := rfl
    have hh := (q.comp p m).map_smul_univ (fun _ : Fin m => u) (fun _ => (1 : ℂ))
    calc
      (q.comp p m) (fun _ => u) = (∏ i : Fin m, u) • (q.comp p m) (fun _ => (1 : ℂ)) := by
        simpa only [smul_eq_mul, mul_one] using hh
      _ = (q.comp p).coeff m * u ^ m := by
        rw [← hcoeff]
        simp only [smul_eq_mul, Finset.prod_const, Finset.card_fin]
        ring
  have hsumCoeff : HasSum (fun m => (q.comp p).coeff m * u ^ m) (F u) :=
    hcompSum.congr_fun fun m => (hterm m).symm
  have hsumTarget : HasSum (fun m =>
      (∑ k ∈ Finset.range (m + 1),
        c k * ((∑ j ∈ Finset.range (m + 1), Polynomial.C (d j) * Polynomial.X ^ j) ^ k).coeff m) *
          u ^ m) (F u) := by
    refine hsumCoeff.congr_fun fun m => ?_
    exact congrArg (fun a : ℂ => a * u ^ m)
      (formal_comp_coeff_eq_truncated_poly hd0 m).symm
  have hFvalue : F u = ∑' k, c k * (∑' j, d j * u ^ j) ^ k := by
    simp [F, Function.comp_apply, hGsum, hDsum]
  exact hFvalue ▸ hsumTarget

end Hilbert16.AdditiveA
