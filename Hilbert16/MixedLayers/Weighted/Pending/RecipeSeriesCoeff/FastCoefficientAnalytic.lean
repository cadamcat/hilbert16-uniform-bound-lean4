import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-!
# Holomorphy of the regrouped endpoint coefficients
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Each endpoint amplitude is a holomorphic coordinate function of the coefficient point. -/
private theorem fastCoeff_amplitudeCoordinate_analyticAt
    (i : Fin (S.left.count + S.right.count)) (x : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun y : MixedCoefficientPoint S => fastAmplitudes y i) x := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.1 j) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.left.count => ℂ) j).comp
        (ContinuousLinearMap.fst ℂ _ _)).analyticAt x
    simpa [fastAmplitudes, Fin.append_left] using h
  · have h : AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.2.1 j) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.right.count => ℂ) j).comp
        ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt x
    simpa [fastAmplitudes, Fin.append_right] using h

/-- The endpoint amplitudes depend continuously on the coefficient point. -/
private theorem fastCoeff_amplitudes_continuous :
    Continuous (fun y : MixedCoefficientPoint S => fastAmplitudes y) :=
  continuous_iff_continuousAt.2 fun x => continuousAt_pi.2 fun t =>
    (fastCoeff_amplitudeCoordinate_analyticAt t x).continuousAt

/-- The projection of a coefficient point to its state and parameter coordinates is holomorphic. -/
private theorem fastCoeff_endpointProjection_analyticAt (x : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun y : MixedCoefficientPoint S => (y.2.2.1, y.2.2.2)) x := by
  let L₁ : MixedCoefficientPoint S →L[ℂ]
      (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) :=
    ContinuousLinearMap.snd ℂ _ _
  let L₂ : (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) →L[ℂ]
      (ℂ × ComplexSpace S.ordinaryDimension) :=
    ContinuousLinearMap.snd ℂ _ _
  have h := (L₂.comp L₁).analyticAt x
  convert h using 1
  rfl

/-- A series of holomorphic functions on an open set of a finite-dimensional complex space,
dominated termwise by a summable family of constants, has a holomorphic sum. -/
private theorem fastCoeff_analyticOnNhd_tsum
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Countable ι] [Nonempty ι] {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ}
    {u : ι → ℝ} (hu : Summable u) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hb : ∀ i x, x ∈ U → ‖f i x‖ ≤ u i) :
    AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  classical
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let : Encodable ι := Encodable.ofCountable ι
  let s : ℕ → Finset ι := fun N =>
    (Finset.range N).image (fun n => (Encodable.decode n).getD (Classical.choice ‹Nonempty ι›))
  have hs : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro t
    obtain ⟨N, hN⟩ := (t.image Encodable.encode).exists_nat_subset_range
    apply Filter.eventually_atTop.2
    refine ⟨N, ?_⟩
    intro N' hNN' i hi
    rw [Finset.mem_image]
    refine ⟨Encodable.encode i, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le
        (Finset.mem_range.mp (hN (Finset.mem_image.mpr ⟨i, hi, rfl⟩))) hNN'
    · simp
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hf' : ∀ i, AnalyticOnNhd ℂ (fun y => f i (e.symm y)) (e.symm ⁻¹' U) := by
    intro i
    exact (hf i).compContinuousLinearMap
      (u := (e.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E))
  have hpartial : ∀ N : ℕ,
      AnalyticOnNhd ℂ (fun y => ∑ i ∈ s N, f i (e.symm y)) (e.symm ⁻¹' U) := by
    intro N
    exact Finset.analyticOnNhd_fun_sum (s N) (fun i _ => hf' i)
  have hnet : TendstoUniformlyOn
      (fun t : Finset ι => fun y => ∑ i ∈ t, f i (e.symm y))
      (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
    apply tendstoUniformlyOn_tsum hu
    intro i y hy
    exact hb i (e.symm y) hy
  have hconv : TendstoUniformlyOn
      (fun N y => ∑ i ∈ s N, f i (e.symm y))
      (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
    simpa only [Function.comp_apply] using hnet.seq_tendstoUniformlyOn s hs
  have hG : AnalyticOnNhd ℂ (fun y => ∑' i, f i (e.symm y)) (e.symm ⁻¹' U) :=
    analyticOnNhd_of_tendstoUniformlyOn hU' hpartial hconv
  intro x hx
  have hxe : e x ∈ e.symm ⁻¹' U := by simpa using hx
  have h := (hG (e x) hxe).compContinuousLinearMap
    (u := (e : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))) (x := x)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h

/-- The regrouped endpoint coefficients are holomorphic on twice the amplitude, state and parameter radii.
Source: `08-mixed.tex:1009–1022,1073–1137`. -/
theorem fastTerminalCoefficient_analyticOnNhd {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ)
    (r : ℕ) (τ : ℚ) (ℓ i : ℕ) :
    AnalyticOnNhd ℂ (fastTerminalCoefficient S r τ ℓ i)
      {x | ‖fastAmplitudes x‖ < 2 * κ.amplitude ∧ ‖x.2.2.1‖ < 2 * κ.state ∧
        ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter} := by
  classical
  obtain ⟨maj, hmaj0, hmajSummable, hcoefBound⟩ := κ.endpoint_gevrey r 1 le_rfl
  have hamp0 : 0 ≤ 2 * κ.amplitude := by linarith [κ.amplitude_pos]
  have hrate0 : 0 ≤ κ.gevreyRate := κ.gevreyRate_pos.le
  -- The majorants at the fixed balanced degree `ℓ` are summable over the endpoint indices.
  have hsliceSum : Summable (fun μ : MixedFastIndex S × MixedFastIndex S =>
      maj μ ℓ * (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2)) := by
    have h := hmajSummable.comp_injective
      (i := fun μ : MixedFastIndex S × MixedFastIndex S => (μ, ℓ))
      (fun a b hab => congrArg Prod.fst hab)
    refine h.congr fun μ => ?_
    simp
  let B : MixedFastIndex S × MixedFastIndex S → ℝ := fun μ =>
    κ.gevreyRate ^ i * (i.factorial : ℝ) *
      (maj μ ℓ * (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2))
  have hBsum : Summable B := hsliceSum.mul_left _
  have hBnonneg : ∀ μ, 0 ≤ B μ := fun μ =>
    mul_nonneg (mul_nonneg (pow_nonneg hrate0 _) (Nat.cast_nonneg _))
      (mul_nonneg (hmaj0 μ ℓ) (pow_nonneg hamp0 _))
  let term : MixedFastIndex S × MixedFastIndex S → MixedCoefficientPoint S → ℂ := fun μ x =>
    if mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = τ then
      fastMonomial (fastAmplitudes x) (fun t => μ.1 t + μ.2 t) *
        fastEndpointInfinityCoefficient S r ℓ i μ (x.2.2.1, x.2.2.2)
    else 0
  have hfun : fastTerminalCoefficient S r τ ℓ i = fun x => ∑' μ, term μ x := by
    funext x
    show fastTerminalCoefficient S r τ ℓ i x = ∑' μ, term μ x
    unfold fastTerminalCoefficient
    refine tsum_congr fun μ => ?_
    by_cases hP : mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = τ
    · simp only [term, hP, ↓reduceIte, fastAmplitudes, fastEndpointInfinityCoefficient, mul_div_assoc]
    · simp only [term, hP, ↓reduceIte]
  have hUopen : IsOpen {x : MixedCoefficientPoint S | ‖fastAmplitudes x‖ < 2 * κ.amplitude ∧
      ‖x.2.2.1‖ < 2 * κ.state ∧ ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter} := by
    have h1 : Continuous fun x : MixedCoefficientPoint S => ‖fastAmplitudes x‖ :=
      (fastCoeff_amplitudes_continuous (S := S)).norm
    have h2 : Continuous fun x : MixedCoefficientPoint S => ‖x.2.2.1‖ := by fun_prop
    have h3 : Continuous fun x : MixedCoefficientPoint S =>
        ‖x.2.2.2 - complexify S.parameterCenter‖ := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter
      ((isOpen_lt h2 continuous_const).inter (isOpen_lt h3 continuous_const))
  have hterm_analytic : ∀ μ : MixedFastIndex S × MixedFastIndex S,
      AnalyticOnNhd ℂ (term μ)
        {x : MixedCoefficientPoint S | ‖fastAmplitudes x‖ < 2 * κ.amplitude ∧
          ‖x.2.2.1‖ < 2 * κ.state ∧ ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter} := by
    intro μ x hx
    obtain ⟨-, hstate, hparam⟩ := hx
    by_cases hP : mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = τ
    · simp only [term, hP, ↓reduceIte]
      have hcoef : AnalyticAt ℂ (fun y : MixedCoefficientPoint S =>
          fastEndpointInfinityCoefficient S r ℓ i μ (y.2.2.1, y.2.2.2)) x :=
        (κ.endpoint_analytic r ℓ i μ (x.2.2.1, x.2.2.2) ⟨hstate, hparam⟩).comp_of_eq
          (fastCoeff_endpointProjection_analyticAt x) rfl
      have hmono : AnalyticAt ℂ (fun y : MixedCoefficientPoint S =>
          fastMonomial (fastAmplitudes y) (fun t => μ.1 t + μ.2 t)) x := by
        unfold fastMonomial
        apply Finset.analyticAt_fun_prod Finset.univ
        intro t _
        exact (fastCoeff_amplitudeCoordinate_analyticAt t x).pow _
      exact hmono.mul hcoef
    · simp only [term, hP, ↓reduceIte]
      exact analyticAt_const
  have hterm_bound : ∀ (μ : MixedFastIndex S × MixedFastIndex S) (x : MixedCoefficientPoint S),
      x ∈ {x : MixedCoefficientPoint S | ‖fastAmplitudes x‖ < 2 * κ.amplitude ∧
          ‖x.2.2.1‖ < 2 * κ.state ∧ ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter} →
        ‖term μ x‖ ≤ B μ := by
    intro μ x hx
    obtain ⟨hamp, hstate, hparam⟩ := hx
    by_cases hP : mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = τ
    · simp only [term, hP, ↓reduceIte]
      have hmono : ‖fastMonomial (fastAmplitudes x) (fun t => μ.1 t + μ.2 t)‖ ≤
          (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := by
        unfold fastMonomial
        calc
          ‖∏ t, fastAmplitudes x t ^ (μ.1 t + μ.2 t)‖ ≤
              ∏ t, ‖fastAmplitudes x t ^ (μ.1 t + μ.2 t)‖ := Finset.norm_prod_le _ _
          _ = ∏ t, ‖fastAmplitudes x t‖ ^ (μ.1 t + μ.2 t) := by simp
          _ ≤ ∏ t, (2 * κ.amplitude) ^ (μ.1 t + μ.2 t) := by
            refine Finset.prod_le_prod₀ (fun t _ => pow_nonneg (norm_nonneg _) _) ?_
            intro t _
            exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ t).trans hamp.le) _
          _ = (2 * κ.amplitude) ^ ∑ t, (μ.1 t + μ.2 t) := by
            rw [Finset.prod_pow_eq_pow_sum]
          _ = (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) := by
            simp [additiveFastDegree, Finset.sum_add_distrib]
      have hcoef : ‖fastEndpointInfinityCoefficient S r ℓ i μ (x.2.2.1, x.2.2.2)‖ ≤
          κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ℓ :=
        hcoefBound ℓ i μ x.2.2.1 x.2.2.2 hstate hparam
      rw [norm_mul]
      calc ‖fastMonomial (fastAmplitudes x) (fun t => μ.1 t + μ.2 t)‖ *
            ‖fastEndpointInfinityCoefficient S r ℓ i μ (x.2.2.1, x.2.2.2)‖ ≤
          (2 * κ.amplitude) ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2) *
            (κ.gevreyRate ^ i * (i.factorial : ℝ) * maj μ ℓ) :=
            mul_le_mul hmono hcoef (norm_nonneg _) (pow_nonneg hamp0 _)
        _ = B μ := by simp only [B]; ring
    · simp only [term, hP, ↓reduceIte, norm_zero]
      exact hBnonneg μ
  rw [hfun]
  exact fastCoeff_analyticOnNhd_tsum (f := term) hUopen hBsum hterm_analytic hterm_bound

end Hilbert16.MixedLayers
