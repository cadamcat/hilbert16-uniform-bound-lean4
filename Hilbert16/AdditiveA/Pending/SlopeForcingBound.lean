import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.Pending.CompositionCoeff
import Hilbert16.AdditiveA.Pending.PolyMajorant
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # Majorant of the formal slope coefficients -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Polynomial
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem cauchyCoefficient_norm_le {g : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (Metric.closedBall 0 R))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖g z‖ ≤ M) (m : ℕ) :
    ‖cauchyPowerSeries g 0 R m (fun _ => 1)‖ ≤ M * (R⁻¹) ^ m := by
  have hR0 : 0 ≤ R := le_of_lt hR
  have hcont : Continuous (fun θ : ℝ => ‖g (circleMap 0 R θ)‖) := by
    apply hg.continuousOn.norm.comp_continuous (continuous_circleMap 0 R)
    intro θ
    exact Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hR0 θ)
  have hleint : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 R θ)‖) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), M := by
    apply intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 2 * Real.pi)
      Real.two_pi_pos.le
      (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const
    intro θ _
    apply hM
    exact Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hR0 θ)
  have hconst : (∫ θ in (0 : ℝ)..(2 * Real.pi), M) = (2 * Real.pi) * M := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst] at hleint
  have hnorm := norm_cauchyPowerSeries_le g 0 R m
  have hcoeff : ‖cauchyPowerSeries g 0 R m (fun _ => (1 : ℂ))‖ ≤
      ‖cauchyPowerSeries g 0 R m‖ := by
    calc
      ‖cauchyPowerSeries g 0 R m (fun _ => (1 : ℂ))‖ ≤
          ‖cauchyPowerSeries g 0 R m‖ * ∏ _ : Fin m, ‖(1 : ℂ)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖cauchyPowerSeries g 0 R m‖ := by simp
  calc
    ‖cauchyPowerSeries g 0 R m (fun _ => (1 : ℂ))‖ ≤
        ‖cauchyPowerSeries g 0 R m‖ := hcoeff
    _ ≤ ((2 * Real.pi)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 R θ)‖)) * |R|⁻¹ ^ m := hnorm
    _ ≤ ((2 * Real.pi)⁻¹ * ((2 * Real.pi) * M)) * |R|⁻¹ ^ m := by
      gcongr
    _ = M * (R⁻¹) ^ m := by
      rw [abs_of_pos hR]
      field_simp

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
    intro j _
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
    refine Finset.sum_congr rfl fun i _ => ?_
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
    · rintro ⟨_, hn⟩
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
    · intro a _ b _ hab
      cases hab
      rfl
  have hAcoeff : A.coeff m =
      ∑ k ∈ Finset.range (m + 1),
        c k * ((∑ j ∈ Finset.range (m + 1), Polynomial.C (d j) * Polynomial.X ^ j) ^ k).coeff m := by
    simp [A, P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  change (q.comp p).coeff m = _
  rw [← hBcoeff, ← hpoly]
  exact hAcoeff

private lemma formalFieldArgs_eq (S : AdditiveASpec) (Y : FormalPoint S) (v : ℂ) :
    formalFieldArgs S Y v = formalFieldArgs S Y 0 +
      v • (Fin.append (Fin.append 0 (fun _ : Fin 1 => (1 : ℂ))) 0) := by
  ext j
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j1
    · simp only [formalFieldArgs, Fin.append_left, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_zero, add_zero]
    · simp only [formalFieldArgs, Fin.append_left, Fin.append_right, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_one, zero_add]
  · simp only [formalFieldArgs, Fin.append_right, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_zero, add_zero]

private lemma formalFieldArgs_mem_domain (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius) :
    formalFieldArgs S Y v ∈ S.field.domain := by
  have hX_all : ‖fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i)‖ < ρ := hY.1
  have hη_Y : ‖(fun i : Fin S.ordinaryDimension => Y (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < η := hY.2
  have hX : ‖fun i : Fin S.slow.count => Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))‖ < S.profileRadius := by
    have hle : ‖fun i : Fin S.slow.count => Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))‖ ≤
        ‖fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i)‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      exact norm_le_pi_norm (fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i)) (Fin.castAdd 1 i)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hX_all hρS)
  have hη_lt : ‖(fun i : Fin S.ordinaryDimension => Y (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < S.parameterRadius := lt_of_lt_of_le hη_Y hηS
  exact S.larger_room _ v _ hX hv hη_lt

private lemma differentiableOn_formalField (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) (R : ℝ)
    (hR_lt : R < S.stateRadius) :
    DifferentiableOn ℂ (formalField S Y) (Metric.closedBall 0 R) := by
  let e : FormalPoint S := Fin.append (Fin.append 0 (fun _ : Fin 1 => (1 : ℂ))) 0
  let x0 : FormalPoint S := formalFieldArgs S Y 0
  let L0 : ℂ →L[ℂ] FormalPoint S := (ContinuousLinearMap.id ℂ ℂ).smulRight e
  have hL : Differentiable ℂ (fun v : ℂ => x0 + v • e) := by
    have h : (fun v : ℂ => x0 + v • e) = (fun v : ℂ => x0 + L0 v) := by
      ext v
      simp [L0]
    rw [h]
    exact L0.differentiable.const_add x0
  have hL_eq : ∀ v : ℂ, formalFieldArgs S Y v = x0 + v • e := formalFieldArgs_eq S Y
  have h_maps : Set.MapsTo (fun v : ℂ => x0 + v • e) (Metric.closedBall 0 R) S.field.domain := by
    intro v hv
    dsimp only
    rw [← hL_eq v]
    have hv_norm : ‖v‖ ≤ R := mem_closedBall_zero_iff.mp hv
    exact formalFieldArgs_mem_domain S hρS hηS hY (lt_of_le_of_lt hv_norm hR_lt)
  have h_diff : DifferentiableOn ℂ S.field.value S.field.domain :=
    S.field.analytic.differentiableOn
  have h_comp := h_diff.comp hL.differentiableOn h_maps
  refine h_comp.congr fun v _ => ?_
  dsimp only [Function.comp_apply]
  rw [← hL_eq v]
  rfl

private lemma norm_formalField_le (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) (R : ℝ)
    (hR_lt : R < S.stateRadius) (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖formalField S Y z‖ ≤ S.field.bound := by
  have hz_norm : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hmem := formalFieldArgs_mem_domain S hρS hηS hY (lt_of_le_of_lt hz_norm hR_lt)
  exact S.field.bounded _ hmem

private lemma coeff_sum_range_C_mul_X_pow {R : Type*} [Semiring R] (k : ℕ) (c : ℕ → R) (j : ℕ) :
    (∑ i ∈ Finset.range (k + 1), Polynomial.C (c i) * Polynomial.X ^ i).coeff j =
      if j ≤ k then c j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      split_ifs with hji
      · exact False.elim (hij hji.symm)
      · rfl
    · intro hj'
      exact False.elim (hj' (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · apply Finset.sum_eq_zero
    intro i hi
    split_ifs with hji
    · have : j ≤ k := hji ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact False.elim (hj this)
    · rfl

private lemma formalMultilinearSeries_eq_ofScalars (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    p = FormalMultilinearSeries.ofScalars ℂ p.coeff := by
  ext n
  exact (FormalMultilinearSeries.coeff_ofScalars (p := p.coeff) (n := n)).symm






/- Proof sketch. As for `formal_forcing_bound`: `v ↦ formalField S Y v` is analytic on
`‖v‖ < S.stateRadius` with `‖·‖ ≤ bound`, so `formalField S Y v = ∑ c_n v ^ n` with
`‖c_n‖ ≤ bound / s ^ n`, `s = stateRadius / 2`, and its derivative
`formalStateSlope S Y v = ∑ (m+1) c_{m+1} v ^ m` (termwise differentiation of a power series,
`HasFPowerSeriesOnBall.hasSum_derivSeries` or `hasDerivAt_tsum`), with
`‖(m+1) c_{m+1}‖ ≤ (m+1) bound / s ^ (m+1)`. Compose with the polynomial
(`hasSum_comp_coeff` with `c m := (m+1) c_{m+1}`), identify the `k`-th Taylor coefficient, and
bound with `poly_majorant_facts`. -/
set_option maxHeartbeats 4000000 in
/-- The `k`-th slope coefficient along a state polynomial with coefficients
bounded by `M i` is bounded through the derivative majorant of the field. -/
theorem formal_slope_forcing_bound (S : AdditiveASpec) {ρ η : ℝ} (hρS : ρ ≤ S.profileRadius)
    (hηS : η ≤ S.parameterRadius) (k : ℕ) {a : ℕ → ℂ} {M : ℕ → ℝ} (ha0 : a 0 = 0)
    (haM : ∀ i ≤ k, ‖a i‖ ≤ M i) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) :
    ‖iteratedDeriv k (fun h => formalStateSlope S Y
        (∑ i ∈ Finset.range (k + 1), a i * h ^ i)) 0 / (k.factorial : ℂ)‖ ≤
      ∑ m ∈ Finset.range (k + 1), ((m : ℝ) + 1) * S.field.bound / (S.stateRadius / 2) ^ (m + 1) *
        ((∑ i ∈ Finset.range (k + 1), C (M i) * X ^ i) ^ m).coeff k := by
  set s := S.stateRadius / 2 with hsdef
  have hs_pos : 0 < s := by
    have := S.stateRadius_positive
    linarith
  have hs_lt : s < S.stateRadius := by
    have := S.stateRadius_positive
    linarith
  have hdiff := differentiableOn_formalField S hρS hηS hY s hs_lt
  have hbound := norm_formalField_le S hρS hηS hY s hs_lt
  let s_nn : NNReal := ⟨s, hs_pos.le⟩
  have hs_nn_pos : 0 < s_nn := hs_pos
  let p := cauchyPowerSeries (formalField S Y) 0 (s_nn : ℝ)
  have hpower : HasFPowerSeriesOnBall (formalField S Y) p 0 s_nn :=
    DifferentiableOn.hasFPowerSeriesOnBall (R := s_nn) hdiff hs_nn_pos
  have hp_coeff_le (m : ℕ) : ‖p m (fun _ => (1 : ℂ))‖ ≤ S.field.bound * (s⁻¹) ^ m :=
    cauchyCoefficient_norm_le hs_pos hdiff hbound m

  let ev : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  let R := ev.compFormalMultilinearSeries p.derivSeries
  have hderivPower : HasFPowerSeriesOnBall (formalStateSlope S Y) R 0 s_nn :=
    (ev.comp_hasFPowerSeriesOnBall hpower.fderiv).congr fun u _ => fderiv_apply_one_eq_deriv.symm

  have hRcoeff (n : ℕ) : R.coeff n = ((n + 1 : ℕ) : ℂ) * p.coeff (n + 1) := by
    have hfact := hderivPower.factorial_smul (1 : ℂ) n
    have hfact' : (n.factorial : ℂ) * R.coeff n = iteratedDeriv n (formalStateSlope S Y) 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, ← hfact, nsmul_eq_mul]
      rfl
    have hcoeff (m : ℕ) : iteratedDeriv m (formalField S Y) 0 =
        (m.factorial : ℂ) * p.coeff m := by
      have hf := hpower.factorial_smul (1 : ℂ) m
      rw [iteratedDeriv_eq_iteratedFDeriv, ← hf, nsmul_eq_mul]
      rfl
    rw [show formalStateSlope S Y = deriv (formalField S Y) by rfl,
      ← iteratedDeriv_succ', hcoeff (n + 1)] at hfact'
    have hmul : (n.factorial : ℂ) * R.coeff n =
        (n.factorial : ℂ) * (((n + 1 : ℕ) : ℂ) * p.coeff (n + 1)) := by
      calc
        (n.factorial : ℂ) * R.coeff n =
            ((n + 1).factorial : ℂ) * p.coeff (n + 1) := hfact'
        _ = (n.factorial : ℂ) * (((n + 1 : ℕ) : ℂ) * p.coeff (n + 1)) := by
          simp only [Nat.factorial_succ, Nat.cast_mul]
          ring
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hmul

  have hRnorm (n : ℕ) : ‖R.coeff n‖ ≤ ((n : ℝ) + 1) * S.field.bound / s ^ (n + 1) := by
    rw [hRcoeff n, norm_mul, Complex.norm_natCast]
    have hp := hp_coeff_le (n + 1)
    have hp' : ‖p.coeff (n + 1)‖ ≤ S.field.bound * (s⁻¹) ^ (n + 1) := hp
    push_cast
    calc
      ((n : ℝ) + 1) * ‖p.coeff (n + 1)‖ ≤
          ((n : ℝ) + 1) * (S.field.bound * (s⁻¹) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hp' (by positivity)
      _ = ((n : ℝ) + 1) * S.field.bound / s ^ (n + 1) := by
        rw [inv_pow, ← div_eq_mul_inv, mul_div_assoc]

  have hR_eq : R = FormalMultilinearSeries.ofScalars ℂ R.coeff :=
    formalMultilinearSeries_eq_ofScalars R
  have hG_at : HasFPowerSeriesAt (formalStateSlope S Y)
      (FormalMultilinearSeries.ofScalars ℂ R.coeff) 0 := by
    rw [← hR_eq]
    exact hderivPower.hasFPowerSeriesAt

  let P : ℂ → ℂ := fun h => ∑ i ∈ Finset.range (k + 1), a i * h ^ i
  have hP0 : P 0 = 0 := by
    dsimp [P]
    rw [Finset.sum_range_succ']
    simp [ha0]
  let d : ℕ → ℂ := fun i => if i ≤ k then a i else 0
  have hd0 : d 0 = 0 := by simp [d, ha0]
  let p_d := FormalMultilinearSeries.ofScalars ℂ d
  have hd_zero : ∀ᶠ n in Filter.atTop, d n = 0 := by
    refine Filter.eventually_atTop.mpr ⟨k + 1, fun n hn => ?_⟩
    dsimp [d]
    split_ifs with h
    · omega
    · rfl
  have hp_d_zero : ∀ᶠ n in Filter.atTop, p_d n = 0 := by
    refine hd_zero.mono fun n hn => ?_
    simp [p_d, hn]
  have hp_d_rad : p_d.radius = ⊤ := p_d.radius_eq_top_of_eventually_eq_zero hp_d_zero
  have hP_ball : HasFPowerSeriesOnBall p_d.sum p_d 0 ⊤ := by
    have h := p_d.hasFPowerSeriesOnBall (hp_d_rad.symm ▸ ENNReal.zero_lt_top)
    rwa [hp_d_rad] at h
  have hP_sum (h : ℂ) : p_d.sum h = P h := by
    change FormalMultilinearSeries.ofScalarsSum d h = P h
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp_rw [smul_eq_mul]
    have hfinite : (∑' i : ℕ, d i * h ^ i) = ∑ i ∈ Finset.range (k + 1), d i * h ^ i := by
      apply tsum_eq_sum
      intro i hi
      have : k < i := not_lt.mp fun hlt => hi (Finset.mem_range.mpr hlt)
      have : ¬(i ≤ k) := by omega
      simp [d, this]
    rw [hfinite]
    dsimp [P]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp [d, this]
  have hP_at : HasFPowerSeriesAt P p_d 0 := by
    have h := hP_ball.congr (fun h _ => hP_sum h)
    exact h.hasFPowerSeriesAt

  have hG_at' : HasFPowerSeriesAt (formalStateSlope S Y)
      (FormalMultilinearSeries.ofScalars ℂ R.coeff) (P 0) := by
    rw [hP0]
    exact hG_at
  have hcomp : HasFPowerSeriesAt (formalStateSlope S Y ∘ P)
      ((FormalMultilinearSeries.ofScalars ℂ R.coeff).comp p_d) 0 :=
    hG_at'.comp hP_at

  let compSeries := (FormalMultilinearSeries.ofScalars ℂ R.coeff).comp p_d
  rcases hcomp with ⟨r_comp, hr_comp⟩
  have hderiv_k := hr_comp.factorial_smul (1 : ℂ) k
  have hderiv_k' : (k.factorial : ℂ) * compSeries.coeff k =
      iteratedDeriv k (fun h => formalStateSlope S Y (P h)) 0 := by
    rw [show (fun h => formalStateSlope S Y (P h)) = formalStateSlope S Y ∘ P by rfl]
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hderiv_k, nsmul_eq_mul]
    rfl
  have hdiv_k : compSeries.coeff k =
      iteratedDeriv k (fun h => formalStateSlope S Y (P h)) 0 / (k.factorial : ℂ) := by
    rw [← hderiv_k']
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

  let P_poly := ∑ i ∈ Finset.range (k + 1), Polynomial.C (a i) * Polynomial.X ^ i
  let Q_poly := ∑ i ∈ Finset.range (k + 1), Polynomial.C (M i) * Polynomial.X ^ i
  have hcomp_coeff := formal_comp_coeff_eq_truncated_poly (c := R.coeff) hd0 k
  have hd_eq_a : (∑ j ∈ Finset.range (k + 1), Polynomial.C (d j) * Polynomial.X ^ j) = P_poly := by
    dsimp [P_poly]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp [d, this]
  have hcomp_eq : compSeries.coeff k =
      ∑ m ∈ Finset.range (k + 1), R.coeff m * (P_poly ^ m).coeff k := by
    rw [hcomp_coeff, hd_eq_a]

  have hPQ (j : ℕ) : ‖P_poly.coeff j‖ ≤ Q_poly.coeff j := by
    dsimp [P_poly, Q_poly]
    rw [coeff_sum_range_C_mul_X_pow, coeff_sum_range_C_mul_X_pow]
    split_ifs with hj
    · exact haM j hj
    · simp
  have hQ_nonneg (j : ℕ) : 0 ≤ Q_poly.coeff j := by
    dsimp [Q_poly]
    rw [coeff_sum_range_C_mul_X_pow]
    split_ifs with hj
    · exact (norm_nonneg (a j)).trans (haM j hj)
    · rfl
  have h_poly_bound (m : ℕ) : ‖(P_poly ^ m).coeff k‖ ≤ (Q_poly ^ m).coeff k :=
    poly_majorant_facts.1 P_poly Q_poly hPQ m k

  calc
    ‖iteratedDeriv k (fun h => formalStateSlope S Y (∑ i ∈ Finset.range (k + 1), a i * h ^ i)) 0 /
        (k.factorial : ℂ)‖ = ‖compSeries.coeff k‖ := by
      congr 1
      exact hdiv_k.symm
    _ = ‖∑ m ∈ Finset.range (k + 1), R.coeff m * (P_poly ^ m).coeff k‖ := by rw [hcomp_eq]
    _ ≤ ∑ m ∈ Finset.range (k + 1), ‖R.coeff m * (P_poly ^ m).coeff k‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.range (k + 1), ‖R.coeff m‖ * ‖(P_poly ^ m).coeff k‖ := by
      simp only [norm_mul]
    _ ≤ ∑ m ∈ Finset.range (k + 1),
          ((m : ℝ) + 1) * S.field.bound / s ^ (m + 1) * (Q_poly ^ m).coeff k := by
      apply Finset.sum_le_sum
      intro m _
      have h1 := hRnorm m
      have h2 := h_poly_bound m
      have h3 : 0 ≤ ((m : ℝ) + 1) * S.field.bound / s ^ (m + 1) := by
        have := S.field.bound_positive
        positivity
      exact mul_le_mul h1 h2 (norm_nonneg _) h3

end Hilbert16.AdditiveA
