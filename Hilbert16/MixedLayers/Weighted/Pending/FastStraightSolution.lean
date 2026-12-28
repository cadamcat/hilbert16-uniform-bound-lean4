import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.Weighted.Pending.FastFieldEstimates
import Hilbert16.MixedLayers.Weighted.Pending.FastProfileBound
import Hilbert16.MixedLayers.Weighted.Pending.FastPropagatedVolterra
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private theorem analyticOnNhd_mixedStraight_append {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {m n : ℕ} {U : Set P} {f : P → ComplexSpace m} {g : P → ComplexSpace n}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun p => Fin.append (f p) (g p)) U := by
  refine AnalyticOnNhd.pi fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticOnNhd_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticOnNhd_pi_iff.mp hg) j

private theorem continuousOn_mixedStraight_append {P : Type*} [TopologicalSpace P] {m n : ℕ} {U : Set P}
    {f : P → ComplexSpace m} {g : P → ComplexSpace n}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ContinuousOn (fun p => Fin.append (f p) (g p)) U := by
  refine continuousOn_pi.2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (continuousOn_pi.mp hf) j
  · simpa only [Fin.append_right] using (continuousOn_pi.mp hg) j

private theorem analyticOnNhd_mixedStraight_profiles {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {U : Set P} (R : MixedRateList)
    (hR : ∀ j, R.slope j = 0) {L W : P → ℂ} {E : P → ComplexSpace R.count}
    (hL : AnalyticOnNhd ℂ L U) (hE : AnalyticOnNhd ℂ E U) (t : ℂ) :
    AnalyticOnNhd ℂ (fun p => mixedComplexProfiles R (L p) (W p) t (E p)) U := by
  refine AnalyticOnNhd.pi fun j => ?_
  have hEq : (fun p => mixedComplexProfiles R (L p) (W p) t (E p) j) =
      fun p => E p j * Complex.exp (-((R.intercept j : ℂ) * L p * t)) := by
    funext p
    simp [mixedComplexProfiles, hR j]
  rw [hEq]
  have hArg : AnalyticOnNhd ℂ (fun p => -((R.intercept j : ℂ) * L p * t)) U := by
    exact ((analyticOnNhd_const.mul hL).mul analyticOnNhd_const).neg
  exact (analyticOnNhd_pi_iff.mp hE j).mul hArg.cexp

private theorem continuousOn_mixedStraight_profiles {P : Type*} [TopologicalSpace P] {U : Set P}
    (R : MixedRateList) (hR : ∀ j, R.slope j = 0) {L W t : P → ℂ}
    {E : P → ComplexSpace R.count} (hL : ContinuousOn L U) (ht : ContinuousOn t U)
    (hE : ContinuousOn E U) :
    ContinuousOn (fun p => mixedComplexProfiles R (L p) (W p) (t p) (E p)) U := by
  have hEq : (fun p => mixedComplexProfiles R (L p) (W p) (t p) (E p)) =
      fun p j => E p j * Complex.exp (-((R.intercept j : ℂ) * L p * t p)) := by
    funext p
    funext j
    simp [mixedComplexProfiles, hR j]
  rw [hEq]
  refine continuousOn_pi.mpr fun j => ?_
  have hEj := (continuousOn_pi.mp hE) j
  have hArg : ContinuousOn (fun p => -((R.intercept j : ℂ) * L p * t p)) U := by
    exact ((continuousOn_const.mul hL).mul ht).neg
  exact hEj.mul (Complex.continuous_exp.continuousOn.comp hArg fun _ _ => Set.mem_univ _)

private theorem mixedStraight_analytic_L {S : MixedSpec}
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} :
    AnalyticOnNhd ℂ (fun p => p.1.1) U :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
    (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))).analyticOnNhd U

private theorem mixedStraight_analytic_W {S : MixedSpec}
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} :
    AnalyticOnNhd ℂ (fun p => p.1.2) U :=
  ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
    (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))).analyticOnNhd U

private theorem mixedStraight_analytic_E {S : MixedSpec}
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} :
    AnalyticOnNhd ℂ (fun p => p.2.1) U :=
  ((ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count)
      (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))).comp
    (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S))).analyticOnNhd U

private theorem mixedStraight_analytic_H {S : MixedSpec}
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} :
    AnalyticOnNhd ℂ (fun p => p.2.2.1) U :=
  ((ContinuousLinearMap.fst ℂ (ComplexSpace S.right.count)
      (ℂ × ComplexSpace S.ordinaryDimension)).comp
    ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
        (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))).comp
      (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S)))).analyticOnNhd U

private theorem mixedStraight_analytic_state {S : MixedSpec}
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} :
    AnalyticOnNhd ℂ (fun p => p.2.2.2.1) U := by
  have hcoeff : AnalyticOnNhd ℂ (fun p : ((ℂ × ℂ) × MixedCoefficientPoint S) => p.2) U :=
    analyticOnNhd_snd
  have htail : AnalyticOnNhd ℂ
      (fun p : ((ℂ × ℂ) × MixedCoefficientPoint S) => p.2.2) U := by
    have h := (analyticOnNhd_snd : AnalyticOnNhd ℂ
      (fun x : MixedCoefficientPoint S => x.2) Set.univ).comp hcoeff
        (fun _ _ => Set.mem_univ _)
    simpa only [Function.comp_def] using h
  have hpair : AnalyticOnNhd ℂ
      (fun p : ((ℂ × ℂ) × MixedCoefficientPoint S) => p.2.2.2) U := by
    have h := (analyticOnNhd_snd : AnalyticOnNhd ℂ
      (fun x : ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension) => x.2)
      Set.univ).comp htail (fun _ _ => Set.mem_univ _)
    simpa only [Function.comp_def] using h
  have hstate : AnalyticOnNhd ℂ
      (fun p : ((ℂ × ℂ) × MixedCoefficientPoint S) => p.2.2.2.1) U := by
    have h := (analyticOnNhd_fst : AnalyticOnNhd ℂ
      (fun x : ℂ × ComplexSpace S.ordinaryDimension => x.1) Set.univ).comp hpair
        (fun _ _ => Set.mem_univ _)
    simpa only [Function.comp_def] using h
  exact hstate

private theorem mixedStraight_analytic_eta {S : MixedSpec}
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} :
    AnalyticOnNhd ℂ (fun p => p.2.2.2.2) U := by
  have hcoeff : AnalyticOnNhd ℂ (fun p : ((ℂ × ℂ) × MixedCoefficientPoint S) => p.2) U :=
    analyticOnNhd_snd
  have htail : AnalyticOnNhd ℂ
      (fun p : ((ℂ × ℂ) × MixedCoefficientPoint S) => p.2.2) U := by
    have h := (analyticOnNhd_snd : AnalyticOnNhd ℂ
      (fun x : MixedCoefficientPoint S => x.2) Set.univ).comp hcoeff
        (fun _ _ => Set.mem_univ _)
    simpa only [Function.comp_def] using h
  have hpair : AnalyticOnNhd ℂ
      (fun p : ((ℂ × ℂ) × MixedCoefficientPoint S) => p.2.2.2) U := by
    have h := (analyticOnNhd_snd : AnalyticOnNhd ℂ
      (fun x : ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension) => x.2)
      Set.univ).comp htail (fun _ _ => Set.mem_univ _)
    simpa only [Function.comp_def] using h
  have heta : AnalyticOnNhd ℂ
      (fun p : ((ℂ × ℂ) × MixedCoefficientPoint S) => p.2.2.2.2) U := by
    have h := (analyticOnNhd_snd : AnalyticOnNhd ℂ
      (fun x : ℂ × ComplexSpace S.ordinaryDimension => x.2) Set.univ).comp hpair
        (fun _ _ => Set.mem_univ _)
    simpa only [Function.comp_def] using h
  exact heta

private theorem mixedStraight_amplitude_bounds (S : MixedSpec) :
    152 * S.field.bound * mixedFastPassageAmplitude (mixedRoomData S) /
        (S.profileRadius * S.fastLower) ≤ S.stateRadius / 8 ∧
      304 * S.field.bound * mixedFastPassageAmplitude (mixedRoomData S) /
        (S.profileRadius * S.stateRadius * S.fastLower) ≤ 1 / 2 := by
  let a := mixedFastPassageAmplitude (mixedRoomData S)
  let N : ℝ := (↑(S.left.count + S.right.count : ℕ) + 1)
  let D : ℝ := |S.field.bound| + 1
  let C : ℝ := S.stateRadius * S.profileRadius * S.fastLower
  have hN : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show 1 ≤ S.left.count + S.right.count + 1 by omega)
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos S.stateRadius_positive S.profileRadius_positive) S.fastLower_positive
  have hDN : D ≤ D * N := by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hN)]
  have hA : a ≤ (C / (D * N)) / 65536 := by
    dsimp [a, C, D, N, mixedFastPassageAmplitude]
    simp only [mixedRoomData]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hA' : a ≤ C / (D * 65536) := by
    calc
      a ≤ (C / (D * N)) / 65536 := hA
      _ ≤ (C / D) / 65536 := by
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left hC.le hD hDN) (by norm_num)
      _ = C / (D * 65536) := by ring
  have hB : S.field.bound ≤ D := by
    dsimp [D]
    rw [abs_of_pos S.field.bound_positive]
    linarith
  have hBD : S.field.bound / D ≤ 1 := by
    rw [div_le_iff₀ hD]
    nlinarith [hB]
  have hState : 0 ≤ S.stateRadius := S.stateRadius_positive.le
  have hFirst : 152 * S.field.bound * a / (S.profileRadius * S.fastLower) ≤
      S.stateRadius * (152 / 65536) := by
    calc
      152 * S.field.bound * a / (S.profileRadius * S.fastLower) ≤
          152 * S.field.bound * (C / (D * 65536)) / (S.profileRadius * S.fastLower) := by
            apply div_le_div_of_nonneg_right _ (mul_pos S.profileRadius_positive S.fastLower_positive).le
            exact mul_le_mul_of_nonneg_left hA'
              (mul_nonneg (by norm_num) S.field.bound_positive.le)
      _ = S.stateRadius * (152 / 65536) * (S.field.bound / D) := by
            dsimp [C]
            field_simp [hD.ne', S.profileRadius_positive.ne', S.fastLower_positive.ne']
            <;> ring
      _ ≤ S.stateRadius * (152 / 65536) := by
            calc
              S.stateRadius * (152 / 65536) * (S.field.bound / D) ≤
                  S.stateRadius * (152 / 65536) * 1 :=
                mul_le_mul_of_nonneg_left hBD
                  (mul_nonneg hState (by norm_num : (0 : ℝ) ≤ 152 / 65536))
              _ = S.stateRadius * (152 / 65536) := by ring
  have hSecond : 304 * S.field.bound * a / (S.profileRadius * S.stateRadius * S.fastLower) ≤
      304 / 65536 := by
    calc
      304 * S.field.bound * a / (S.profileRadius * S.stateRadius * S.fastLower) ≤
          304 * S.field.bound * (C / (D * 65536)) /
            (S.profileRadius * S.stateRadius * S.fastLower) := by
              apply div_le_div_of_nonneg_right _
                (mul_pos (mul_pos S.profileRadius_positive S.stateRadius_positive) S.fastLower_positive).le
              exact mul_le_mul_of_nonneg_left hA'
                (mul_nonneg (by norm_num) S.field.bound_positive.le)
      _ = (304 / 65536) * (S.field.bound / D) := by
            dsimp [C]
            field_simp [hD.ne', S.profileRadius_positive.ne', S.stateRadius_positive.ne',
              S.fastLower_positive.ne']
            <;> ring
      _ ≤ 304 / 65536 := by
            calc
              (304 / 65536) * (S.field.bound / D) =
                  (S.field.bound / D) * (304 / 65536) := by ring
              _ ≤ 1 * (304 / 65536) :=
                mul_le_mul_of_nonneg_right hBD (by norm_num : (0 : ℝ) ≤ 304 / 65536)
              _ = 304 / 65536 := by ring
  refine ⟨?_, ?_⟩
  · calc
      152 * S.field.bound * a / (S.profileRadius * S.fastLower) ≤
          S.stateRadius * (152 / 65536) := hFirst
      _ ≤ S.stateRadius * (1 / 8) :=
          mul_le_mul_of_nonneg_left (by norm_num) hState
      _ = S.stateRadius / 8 := by ring
  · exact hSecond.trans (by norm_num)

private theorem mixedStraight_clock_conditions {T : ℝ} {q : ℂ × ℂ}
    (hq : q ∈ mixedFastStraightClocks T 17) :
    T < q.1.re ∧ ‖q.1‖ < 19 * q.1.re ∧ T < q.2.re := by
  have hq' : T < q.1.re ∧ ‖q.1‖ < (2 + 17) * q.1.re ∧ T < q.2.re := by
    simpa [mixedFastStraightClocks] using hq
  norm_num at hq'
  exact hq'

private def mixedStraightArgument {S : MixedSpec}
    (p : (ℂ × ℂ) × MixedCoefficientPoint S) (s : ℝ) (y : ℂ) :
    ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append
    (mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1)
    (mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1))
    (fun _ : Fin 1 => y)) p.2.2.2.2

private def mixedStraightG {S : MixedSpec}
    (p : (ℂ × ℂ) × MixedCoefficientPoint S) (s : ℝ) (y : ℂ) : ℂ :=
  p.1.1 * S.field.value (mixedStraightArgument p s y)

private lemma mixedStraight_exp_im_zero {z : ℂ} (hz : z.im = 0) :
    (Complex.exp z).im = 0 := by
  have hz' : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using hz
  rw [hz']
  exact Complex.exp_ofReal_im z.re

private lemma mixedStraight_profiles_im_zero (R : MixedRateList)
    (hR : ∀ j, R.slope j = 0) {L W t : ℂ} {E : ComplexSpace R.count}
    (hL : L.im = 0) (ht : t.im = 0) (hE : ∀ j, (E j).im = 0) :
    ∀ j, (mixedComplexProfiles R L W t E j).im = 0 := by
  intro j
  have hEq : mixedComplexProfiles R L W t E j =
      E j * Complex.exp (-((R.intercept j : ℂ) * L * t)) := by
    simp [mixedComplexProfiles, hR j]
  rw [hEq]
  have harg : (-((R.intercept j : ℂ) * L * t)).im = 0 := by
    simp [Complex.mul_im, hL, ht]
  simp [Complex.mul_im, hE j, mixedStraight_exp_im_zero harg]

private theorem mixedStraight_complexify_append {m n : ℕ} (x : Space m) (y : Space n) :
    complexify (Fin.append x y) = Fin.append (complexify x) (complexify y) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, complexify]
  · simp only [Fin.append_right, complexify]

private theorem mixedStraight_propagated_derivative {Ω : Set ℂ} {W y₀ : ℂ}
    {G : ℝ → ℂ → ℂ} {u : ℝ → ℂ}
    (hGc : ContinuousOn (fun x : ℝ × ℂ => G x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ Ω))
    (hucont : ContinuousOn u (Icc (0 : ℝ) 1))
    (huΩ : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Ω)
    (huEq : ∀ t ∈ Icc (0 : ℝ) 1,
      u t = Complex.exp (-(W * (t : ℂ))) * y₀ +
        ∫ s in (0 : ℝ)..t, Complex.exp (-(W * ((t - s) : ℝ))) * G s (u s)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u (-W * u t + G t (u t)) (Icc (0 : ℝ) 1) t := by
  let F : ℝ → ℂ := fun s => Complex.exp (W * (s : ℂ)) * G s (u s)
  have hFcont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    have hmap : ContinuousOn (fun s : ℝ => (s, u s)) (Icc (0 : ℝ) 1) :=
      continuousOn_id.prodMk hucont
    have hmaps : MapsTo (fun s : ℝ => (s, u s)) (Icc (0 : ℝ) 1)
        (Icc (0 : ℝ) 1 ×ˢ Ω) := fun s hs => ⟨hs, huΩ s hs⟩
    have hGu := hGc.comp hmap hmaps
    have hexp : ContinuousOn (fun s : ℝ => Complex.exp (W * (s : ℂ)))
        (Icc (0 : ℝ) 1) := by fun_prop
    exact hexp.mul hGu
  have hkernel (t : ℝ) :
      ∫ s in (0 : ℝ)..t, Complex.exp (-(W * ((t - s) : ℝ))) * G s (u s) =
        Complex.exp (-(W * (t : ℂ))) * ∫ s in (0 : ℝ)..t, F s := by
    calc
      ∫ s in (0 : ℝ)..t, Complex.exp (-(W * ((t - s) : ℝ))) * G s (u s) =
          ∫ s in (0 : ℝ)..t,
            Complex.exp (-(W * (t : ℂ))) *
              (Complex.exp (W * (s : ℂ)) * G s (u s)) := by
                apply intervalIntegral.integral_congr
                intro s _
                have hlin : W * ((t - s : ℝ) : ℂ) = W * (t : ℂ) - W * (s : ℂ) := by
                  push_cast
                  ring
                change Complex.exp (-(W * ((t - s : ℝ) : ℂ))) * G s (u s) =
                  Complex.exp (-(W * (t : ℂ))) *
                    (Complex.exp (W * (s : ℂ)) * G s (u s))
                rw [hlin]
                have hsum : -(W * (t : ℂ) - W * (s : ℂ)) =
                    -(W * (t : ℂ)) + W * (s : ℂ) := by abel
                rw [hsum, Complex.exp_add]
                <;> ring
      _ = Complex.exp (-(W * (t : ℂ))) * ∫ s in (0 : ℝ)..t, F s := by
            rw [intervalIntegral.integral_const_mul]
  have huFact : ∀ t ∈ Icc (0 : ℝ) 1,
      u t = Complex.exp (-(W * (t : ℂ))) * (y₀ + ∫ s in (0 : ℝ)..t, F s) := by
    intro t ht
    have hEq := huEq t ht
    rw [hkernel t] at hEq
    calc
      u t = Complex.exp (-(W * (t : ℂ))) * y₀ +
          Complex.exp (-(W * (t : ℂ))) * ∫ s in (0 : ℝ)..t, F s := hEq
      _ = Complex.exp (-(W * (t : ℂ))) * (y₀ + ∫ s in (0 : ℝ)..t, F s) := by ring
  intro t ht
  letI : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
  have hFint : IntervalIntegrable F volume 0 t :=
    (hFcont.mono (Icc_subset_Icc (by norm_num) ht.2)).intervalIntegrable_of_Icc ht.1
  have hFderiv : HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, F r) (F t)
      (Icc (0 : ℝ) 1) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hFint
      (hFcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hFcont.continuousWithinAt ht)
  have hprim : HasDerivWithinAt (fun s => y₀ + ∫ r in (0 : ℝ)..s, F r)
      (F t) (Icc (0 : ℝ) 1) t := by
    exact hFderiv.const_add y₀
  have hlinear : HasDerivAt (fun z : ℂ => z * (-W)) (-W) (t : ℂ) :=
    hasDerivAt_mul_const (-W)
  have harg : HasDerivAt (fun s : ℝ => -(W * (s : ℂ))) (-W) t := by
    have hh := HasDerivAt.comp_ofReal hlinear
    have heq : (fun s : ℝ => (s : ℂ) * (-W)) = fun s : ℝ => -(W * (s : ℂ)) := by
      funext s
      ring
    rw [heq] at hh
    exact hh
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-(W * (s : ℂ))))
      (Complex.exp (-(W * (t : ℂ))) * (-W)) t := by
    simpa using harg.cexp
  have hprod : HasDerivWithinAt
      (fun s : ℝ => Complex.exp (-(W * (s : ℂ))) * (y₀ + ∫ r in (0 : ℝ)..s, F r))
      (Complex.exp (-(W * (t : ℂ))) * (-W) *
          (y₀ + ∫ r in (0 : ℝ)..t, F r) +
        Complex.exp (-(W * (t : ℂ))) * F t)
      (Icc (0 : ℝ) 1) t := by
    exact hexp.hasDerivWithinAt.mul hprim
  have hcancel : Complex.exp (-(W * (t : ℂ))) * Complex.exp (W * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero : -(W * (t : ℂ)) + W * (t : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hderiv :
      Complex.exp (-(W * (t : ℂ))) * (-W) *
          (y₀ + ∫ r in (0 : ℝ)..t, F r) +
        Complex.exp (-(W * (t : ℂ))) * F t = -W * u t + G t (u t) := by
    calc
      _ = -W * (Complex.exp (-(W * (t : ℂ))) *
            (y₀ + ∫ r in (0 : ℝ)..t, F r)) + G t (u t) := by
              dsimp [F]
              rw [← mul_assoc, hcancel]
              ring
      _ = -W * u t + G t (u t) := by rw [← huFact t ht]
  have htarget := hprod.congr (fun s hs => huFact s hs) (huFact t ht)
  convert htarget using 1
  exact hderiv.symm

private theorem mixedStraight_integral_exp_neg_le_inv {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..b, Real.exp (-a * s) ≤ a⁻¹ := by
  have ha0 : -a ≠ 0 := by linarith
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (f := Real.exp) (a := (0 : ℝ)) (b := b) (c := -a)
  have hF : (∫ x in (0 : ℝ)..(-a * b), Real.exp x) = Real.exp (-a * b) - 1 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (-a * b),
        HasDerivAt Real.exp (Real.exp x) x := fun x _ => Real.hasDerivAt_exp x
    have hint : IntervalIntegrable Real.exp MeasureTheory.volume 0 (-a * b) :=
      Real.continuous_exp.intervalIntegrable 0 (-a * b)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have heq : (-a) * (∫ s in (0 : ℝ)..b, Real.exp (-a * s)) = Real.exp (-a * b) - 1 := by
    calc
      (-a) * (∫ s in (0 : ℝ)..b, Real.exp (-a * s)) =
          (-a) • (∫ s in (0 : ℝ)..b, Real.exp (-a * s)) := by simp [smul_eq_mul]
      _ = ∫ x in (-a) * 0..(-a) * b, Real.exp x := hcomp
      _ = ∫ x in (0 : ℝ)..(-a * b), Real.exp x := by rw [mul_zero]
      _ = Real.exp (-a * b) - 1 := hF
  have hexp : 0 ≤ Real.exp (-a * b) := (Real.exp_pos _).le
  rw [← one_div, le_div_iff₀ ha]
  nlinarith [heq]

private theorem mixedStraight_integral_decay_pair {f r : ℝ} (hf : 0 < f) (hr : 0 < r) :
    ∫ s in (0 : ℝ)..1,
      Real.exp (-(f * r * s)) + Real.exp (-(f * r * (1 - s))) ≤ 2 / (f * r) := by
  have hfr : 0 < f * r := mul_pos hf hr
  have hfirst_cont : Continuous (fun s : ℝ => Real.exp (-(f * r * s))) := by fun_prop
  have hsecond_cont : Continuous (fun s : ℝ => Real.exp (-(f * r * (1 - s)))) := by fun_prop
  have hfirst_int : IntervalIntegrable (fun s : ℝ => Real.exp (-(f * r * s))) volume 0 1 :=
    hfirst_cont.intervalIntegrable 0 1
  have hsecond_int : IntervalIntegrable (fun s : ℝ => Real.exp (-(f * r * (1 - s)))) volume 0 1 :=
    hsecond_cont.intervalIntegrable 0 1
  have hfirst : ∫ s in (0 : ℝ)..1, Real.exp (-(f * r * s)) ≤ (f * r)⁻¹ := by
    convert mixedStraight_integral_exp_neg_le_inv hfr (by norm_num : (0 : ℝ) ≤ 1) using 1 <;>
      (congr 1 <;> ring)
  have hreflect :
      ∫ s in (0 : ℝ)..1, Real.exp (-(f * r * (1 - s))) =
        ∫ s in (0 : ℝ)..1, Real.exp (-(f * r * s)) := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left
        (f := fun s : ℝ => Real.exp (-(f * r * s))) (a := (0 : ℝ)) (b := 1) 1)
  have hsum :
      ∫ s in (0 : ℝ)..1,
        Real.exp (-(f * r * s)) + Real.exp (-(f * r * (1 - s))) =
          (∫ s in (0 : ℝ)..1, Real.exp (-(f * r * s))) +
            (∫ s in (0 : ℝ)..1, Real.exp (-(f * r * (1 - s)))) := by
    simpa only [Pi.add_apply] using intervalIntegral.integral_add hfirst_int hsecond_int
  calc
    ∫ s in (0 : ℝ)..1,
        Real.exp (-(f * r * s)) + Real.exp (-(f * r * (1 - s))) =
        (∫ s in (0 : ℝ)..1, Real.exp (-(f * r * s))) +
          (∫ s in (0 : ℝ)..1, Real.exp (-(f * r * (1 - s)))) := hsum
    _ = (∫ s in (0 : ℝ)..1, Real.exp (-(f * r * s))) +
          (∫ s in (0 : ℝ)..1, Real.exp (-(f * r * s))) := by rw [hreflect]
    _ ≤ (f * r)⁻¹ + (f * r)⁻¹ :=
      add_le_add hfirst hfirst
    _ = 2 / (f * r) := by ring

set_option maxHeartbeats 40000000 in
/- Proof sketch. Apply `exists_analytic_propagated_volterra` with parameter `p = ((L, W), x)` on
`U = mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S` (open: as in `isOpen_mixedFastClocks`), `Ω = ball 0 (S.stateRadius / 2)`,
`y₀ p = x.2.2.1` (`‖·‖ < ρ_s/4`, the box centre is `0` by `S.damped_center h`), `lam p = W` (`Re W > T > 0`), and
`G p σ y = L * g(E(σ), H(1 - σ), y, η)` with the profiles of `mixedComplexProfiles` (holomorphic in `p` and `y` where defined:
`S.field.analytic` on the room of `S.larger_room`; `L ≠ 0`). Bounds from `mixedFastField_estimates` with
`r σ := 2 a e^{-f Re L σ} + 2 a e^{-f Re L (1-σ)}` capped by the profile room (`mixedComplexProfiles_norm_le`,
`a = mixedFastPassageAmplitude`, `f = S.fastLower`): `M p σ = 2 B ‖L‖ r σ / ρ_p`, `L p σ = 4 B ‖L‖ r σ / (ρ_p ρ_s)`; since
`‖L‖ < 19 Re L`, `∫₀¹ ‖L‖ e^{-f Re L σ} dσ ≤ 19 / f`, and the definition of `mixedFastPassageAmplitude` gives `∫ M ≤ ρ_s / 8 =: ρ` and
`∫ L ≤ 1/2`; `hball`: `‖e^{-W τ} y₀‖ ≤ ‖y₀‖ < ρ_s/4` and `ρ_s/4 + ρ_s/8 < ρ_s/2`. The derivative: the integral equation
`u τ = e^{-W τ} y₀ + ∫₀^τ e^{-W(τ-σ)} G σ (u σ)` with continuous integrand gives
`u' = -W u + G τ (u τ) = mixedFastField S L W τ (u τ) x` within `Icc 0 1` (factor `e^{-Wτ}` out, FTC
`intervalIntegral.integral_hasDerivWithinAt_right`, product rule). Realness: the real case of the Volterra theorem (`g` is real on
real arguments: `S.field.real_values`). -/
/-- The continued passage along the straight segment: holomorphic in the clocks and the coefficient point, a solution of the
damped equation in real time staying in half the state disk, real at real arguments. Source: `08-mixed.tex:282–297`. -/
theorem mixedFast_straight_solution {S : MixedSpec} (h : S.damped = true) {T : ℝ} (hT : 0 < T) :
    ∃ u : (ℂ × ℂ) × MixedCoefficientPoint S → ℝ → ℂ,
      (∀ τ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun p => u p τ) (mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S)) ∧
      ContinuousOn (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℝ => u q.1 q.2)
        ((mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S) ×ˢ Icc 0 1) ∧
      (∀ p ∈ mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S, u p 0 = p.2.2.2.1 ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, ‖u p τ‖ < S.stateRadius / 2 ∧
          HasDerivWithinAt (u p) (mixedFastField S p.1.1 p.1.2 τ (u p τ) p.2) (Icc 0 1) τ) ∧
      (∀ p ∈ mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S,
        p.1.1.im = 0 → p.1.2.im = 0 → (∀ j, (p.2.1 j).im = 0) → (∀ j, (p.2.2.1 j).im = 0) →
          p.2.2.2.1.im = 0 → (∀ j, (p.2.2.2.2 j).im = 0) →
          ∀ τ ∈ Icc (0 : ℝ) 1, (u p τ).im = 0) := by
  classical
  let a := mixedFastPassageAmplitude (mixedRoomData S)
  let ρ : ℝ := S.stateRadius / 8
  let Ω : Set ℂ := Metric.ball 0 (S.stateRadius / 2)
  let U : Set ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S
  let y₀ : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ := fun p => p.2.2.2.1
  let lam : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ := fun p => p.1.2
  let r : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℝ → ℝ := fun p s =>
    2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) +
      2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s))))
  let pairExp : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℝ → ℝ := fun p s =>
    Real.exp (-(S.fastLower * (p.1.1.re * s))) +
      Real.exp (-(S.fastLower * (p.1.1.re * (1 - s))))
  let M : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℝ → ℝ := fun p s =>
    2 * S.field.bound * ‖p.1.1‖ * r p s / S.profileRadius
  let Λ : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℝ → ℝ := fun p s =>
    4 * S.field.bound * ‖p.1.1‖ * r p s / (S.profileRadius * S.stateRadius)
  let G : (ℂ × ℂ) × MixedCoefficientPoint S → ℝ → ℂ → ℂ := mixedStraightG
  have hclockOpen : IsOpen (mixedFastStraightClocks T 17) := by
    simp only [mixedFastStraightClocks, Set.setOf_and]
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt continuous_const (by fun_prop)))
  have hboxOpen : IsOpen (mixedFastOuterBox S) := by
    simp only [mixedFastOuterBox, mixedCoefficientBox, Set.setOf_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const)))
  have hU : IsOpen U := by
    dsimp [U]
    exact hclockOpen.prod hboxOpen
  have hΩ : IsOpen Ω := by
    dsimp [Ω]
    exact Metric.isOpen_ball
  have hρ : 0 < ρ := by dsimp [ρ]; exact div_pos S.stateRadius_positive (by norm_num)
  have ha : 0 < a := by dsimp [a]; exact mixedFastPassageAmplitude_pos S
  have hy₀ : AnalyticOnNhd ℂ y₀ U := by
    simpa [y₀] using (mixedStraight_analytic_state (U := U))
  have hlam : AnalyticOnNhd ℂ lam U := by
    simpa [lam] using (mixedStraight_analytic_W (U := U))
  have hlamre : ∀ p ∈ U, 0 ≤ (lam p).re := by
    intro p hp
    change p ∈ mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S at hp
    have hclock := mixedStraight_clock_conditions hp.1
    dsimp [lam]
    exact (le_of_lt (lt_trans hT hclock.2.2))
  have hprofileBounds : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1‖ ≤
          2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) ∧
        ‖mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1‖ ≤
          2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) := by
    intro p hp s hs
    change p ∈ mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S at hp
    have hclock := mixedStraight_clock_conditions hp.1
    have hx := hp.2
    change ‖p.2.1‖ < 2 * a ∧ ‖p.2.2.1‖ < 2 * a ∧
      ‖p.2.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4 ∧
      ‖p.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2 at hx
    have hLpos : 0 < p.1.1.re := lt_trans hT hclock.1
    have hreLeft : (p.1.1 * (s : ℂ)).re = p.1.1.re * s := by
      simpa using Complex.re_mul_ofReal p.1.1 s
    have hcast : 1 - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
    have hreRight : (p.1.1 * (1 - (s : ℂ))).re = p.1.1.re * (1 - s) := by
      rw [hcast, Complex.re_mul_ofReal]
    have htimeLeft : 0 ≤ (p.1.1 * (s : ℂ)).re := by
      rw [hreLeft]
      exact mul_nonneg hLpos.le hs.1
    have htimeRight : 0 ≤ (p.1.1 * (1 - (s : ℂ))).re := by
      rw [hreRight]
      exact mul_nonneg hLpos.le (sub_nonneg.mpr hs.2)
    have hdec := mixedComplexProfiles_norm_le h p.1.1 p.1.2 (s : ℂ)
      (by simpa [hreLeft] using htimeLeft)
    have hdecL := hdec.1 p.2.1
    rw [hreLeft] at hdecL
    refine ⟨?_, ?_⟩
    · calc
        ‖mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1‖ ≤
            ‖p.2.1‖ * Real.exp (-(S.fastLower * (p.1.1.re * s))) := hdecL
        _ ≤ 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) :=
          mul_le_mul_of_nonneg_right hx.1.le (Real.exp_nonneg _)
    · have hdecR' := (mixedComplexProfiles_norm_le h p.1.1 p.1.2 (1 - (s : ℂ))
          (by simpa [hreRight] using htimeRight)).2 p.2.2.1
      rw [hreRight] at hdecR'
      calc
        ‖mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1‖ ≤
            ‖p.2.2.1‖ * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) := hdecR'
        _ ≤ 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) :=
          mul_le_mul_of_nonneg_right hx.2.1.le (Real.exp_nonneg _)
  have haProfile : 4 * a < S.profileRadius := by
    have hAupper : a ≤ S.profileRadius / 65536 := by
      simpa [a] using mixedFastPassageAmplitude_le S
    nlinarith [S.profileRadius_positive]
  have h4aHalf : 4 * a ≤ S.profileRadius / 2 := by
    have hAupper : a ≤ S.profileRadius / 65536 := by
      simpa [a] using mixedFastPassageAmplitude_le S
    nlinarith [S.profileRadius_positive]
  have hExpBounds : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
      Real.exp (-(S.fastLower * (p.1.1.re * s))) ≤ 1 ∧
        Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) ≤ 1 := by
    intro p hp s hs
    change p ∈ mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S at hp
    have hclock := mixedStraight_clock_conditions hp.1
    refine ⟨?_, ?_⟩
    · calc
        Real.exp (-(S.fastLower * (p.1.1.re * s))) ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          have hprod : 0 ≤ S.fastLower * (p.1.1.re * s) :=
            mul_nonneg S.fastLower_positive.le (mul_nonneg (le_of_lt (lt_trans hT hclock.1)) hs.1)
          linarith
        _ = 1 := Real.exp_zero
    · calc
        Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          have hprod : 0 ≤ S.fastLower * (p.1.1.re * (1 - s)) :=
            mul_nonneg S.fastLower_positive.le
              (mul_nonneg (le_of_lt (lt_trans hT hclock.1)) (sub_nonneg.mpr hs.2))
          linarith
        _ = 1 := Real.exp_zero
  have hrle : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, r p s ≤ 4 * a := by
    intro p hp s hs
    have he := hExpBounds p hp s hs
    change 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) +
      2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) ≤ 4 * a
    calc
      2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) +
          2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) ≤
        2 * a * 1 + 2 * a * 1 := add_le_add
          (mul_le_mul_of_nonneg_left he.1 (by positivity))
          (mul_le_mul_of_nonneg_left he.2 (by positivity))
      _ = 4 * a := by ring
  have hprofileRoom : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1‖ < S.profileRadius ∧
        ‖mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1‖ < S.profileRadius := by
    intro p hp s hs
    have hb := hprofileBounds p hp s hs
    have he := hExpBounds p hp s hs
    have hleft : ‖mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1‖ ≤ r p s := by
      calc
        _ ≤ 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) := hb.1
        _ ≤ r p s := by
          change 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) ≤
            2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) +
              2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s))))
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.exp_nonneg _))
    have hright : ‖mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1‖ ≤ r p s := by
      calc
        _ ≤ 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) := hb.2
        _ ≤ r p s := by
          change 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) ≤
            2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) +
              2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s))))
          exact le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.exp_nonneg _))
    exact ⟨lt_of_le_of_lt (hleft.trans (hrle p hp s hs)) haProfile,
      lt_of_le_of_lt (hright.trans (hrle p hp s hs)) haProfile⟩
  have hEst : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ω, ∀ z' ∈ Ω,
      ‖S.field.value (Fin.append (Fin.append (Fin.append
          (mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1)
          (mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1))
          (fun _ : Fin 1 => z)) p.2.2.2.2)‖ ≤
          2 * S.field.bound * r p s / S.profileRadius ∧
        ‖S.field.value (Fin.append (Fin.append (Fin.append
          (mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1)
          (mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1))
          (fun _ : Fin 1 => z)) p.2.2.2.2) -
          S.field.value (Fin.append (Fin.append (Fin.append
          (mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1)
          (mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1))
          (fun _ : Fin 1 => z')) p.2.2.2.2)‖ ≤
          4 * S.field.bound * r p s / (S.profileRadius * S.stateRadius) * ‖z - z'‖ := by
    intro p hp s hs z hz z' hz'
    change p ∈ mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S at hp
    have hclock := mixedStraight_clock_conditions hp.1
    have hx := hp.2
    change ‖p.2.1‖ < 2 * a ∧ ‖p.2.2.1‖ < 2 * a ∧
      ‖p.2.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4 ∧
      ‖p.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2 at hx
    have hη : ‖p.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2 := hx.2.2.2
    have hprof := hprofileRoom p hp s hs
    have hpb := hprofileBounds p hp s hs
    have hE_r : ‖mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1‖ ≤ r p s := by
      calc
        _ ≤ 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) := hpb.1
        _ ≤ r p s := by
          change 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) ≤
            2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) +
              2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s))))
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.exp_nonneg _))
    have hH_r : ‖mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1‖ ≤ r p s := by
      calc
        _ ≤ 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) := hpb.2
        _ ≤ r p s := by
          change 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s)))) ≤
            2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) +
              2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s))))
          exact le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.exp_nonneg _))
    have hstate : ‖z‖ < S.stateRadius / 2 := by
      simpa [Ω, Metric.mem_ball, dist_zero_right] using hz
    have hstate' : ‖z'‖ < S.stateRadius / 2 := by
      simpa [Ω, Metric.mem_ball, dist_zero_right] using hz'
    have hrr : 0 < r p s := by
      change 0 < 2 * a * Real.exp (-(S.fastLower * (p.1.1.re * s))) +
        2 * a * Real.exp (-(S.fastLower * (p.1.1.re * (1 - s))))
      positivity
    have hrhalf : r p s ≤ S.profileRadius / 2 := by
      exact (hrle p hp s hs).trans h4aHalf
    exact mixedFastField_estimates h hrr hrhalf
      (mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1)
      (mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1)
      hE_r hH_r p.2.2.2.2 hη z z' hstate hstate'
  have hball : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1,
      Metric.closedBall (Complex.exp (-(lam p * τ)) * y₀ p) ρ ⊆ Ω := by
    intro p hp τ hτ z hz
    change p ∈ mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S at hp
    have hclock := mixedStraight_clock_conditions hp.1
    have hx := hp.2
    change ‖p.2.1‖ < 2 * a ∧ ‖p.2.2.1‖ < 2 * a ∧
      ‖p.2.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4 ∧
      ‖p.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2 at hx
    have hcenter : (S.stateCenter : ℂ) = 0 := by
      simpa using congrArg (fun x : ℝ => (x : ℂ)) (S.damped_center h)
    have hy₀norm : ‖y₀ p‖ < S.stateRadius / 4 := by
      simpa [y₀, hcenter] using hx.2.2.1
    have hWpos : 0 < (lam p).re := by
      dsimp [lam]
      exact lt_trans hT hclock.2.2
    have hWτ : 0 ≤ (lam p * (τ : ℂ)).re := by
      rw [Complex.re_mul_ofReal]
      exact mul_nonneg hWpos.le hτ.1
    have hexp : ‖Complex.exp (-(lam p * (τ : ℂ)))‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.neg_re]
      calc
        Real.exp (-((lam p * (τ : ℂ)).re)) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (neg_nonpos.mpr hWτ)
        _ = 1 := Real.exp_zero
    have hfree : ‖Complex.exp (-(lam p * (τ : ℂ))) * y₀ p‖ ≤ ‖y₀ p‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hexp
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hzNorm : ‖z‖ < S.stateRadius / 2 := by
      calc
        ‖z‖ = ‖(z - Complex.exp (-(lam p * (τ : ℂ))) * y₀ p) +
            Complex.exp (-(lam p * (τ : ℂ))) * y₀ p‖ := by congr 1; ring
        _ ≤ ‖z - Complex.exp (-(lam p * (τ : ℂ))) * y₀ p‖ +
            ‖Complex.exp (-(lam p * (τ : ℂ))) * y₀ p‖ := norm_add_le _ _
        _ ≤ ρ + ‖y₀ p‖ := add_le_add hz hfree
        _ < S.stateRadius / 2 := by dsimp [ρ]; nlinarith [S.stateRadius_positive]
    simpa [Ω, Metric.mem_ball, dist_zero_right] using hzNorm
  let D := U ×ˢ Ω
  have hfst : AnalyticOnNhd ℂ
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ => q.1) D := by
    simpa using ((ContinuousLinearMap.fst ℂ ((ℂ × ℂ) × MixedCoefficientPoint S) ℂ).analyticOnNhd D)
  have hLga : AnalyticOnNhd ℂ
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ => q.1.1.1) D := by
    exact (mixedStraight_analytic_L (U := U)).comp hfst (fun q hq => hq.1)
  have hWga : AnalyticOnNhd ℂ
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ => q.1.1.2) D := by
    exact (mixedStraight_analytic_W (U := U)).comp hfst (fun q hq => hq.1)
  have hEga : AnalyticOnNhd ℂ
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ => q.1.2.1) D := by
    exact (mixedStraight_analytic_E (U := U)).comp hfst (fun q hq => hq.1)
  have hHga : AnalyticOnNhd ℂ
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ => q.1.2.2.1) D := by
    exact (mixedStraight_analytic_H (U := U)).comp hfst (fun q hq => hq.1)
  have hetaGa : AnalyticOnNhd ℂ
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ => q.1.2.2.2.2) D := by
    exact (mixedStraight_analytic_eta (U := U)).comp hfst (fun q hq => hq.1)
  have hdamped := S.damped_rates h
  have hleftSlope : ∀ j, S.left.slope j = 0 := fun j => (hdamped.1 j).1
  have hrightSlope : ∀ j, S.right.slope j = 0 := fun j => (hdamped.2 j).1
  have hstateVec : AnalyticOnNhd ℂ
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ => fun _ : Fin 1 => q.2) D := by
    refine AnalyticOnNhd.pi fun i => ?_
    have hsnd : AnalyticOnNhd ℂ (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ => q.2) D := by
      simpa using ((ContinuousLinearMap.snd ℂ ((ℂ × ℂ) × MixedCoefficientPoint S) ℂ).analyticOnNhd D)
    simpa using hsnd
  have hetaGa' := hetaGa
  have hargMap : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω,
      mixedStraightArgument p s y ∈ S.field.domain := by
    intro p hp s hs y hy
    change p ∈ mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S at hp
    rcases hp with ⟨hclk0, hx⟩
    have hclk := mixedStraight_clock_conditions hclk0
    change ‖p.2.1‖ < 2 * a ∧ ‖p.2.2.1‖ < 2 * a ∧
      ‖p.2.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4 ∧
      ‖p.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2 at hx
    have hprof := hprofileRoom p ⟨hclk0, hx⟩ s hs
    have hcenter : (S.stateCenter : ℂ) = 0 := by
      simpa using congrArg (fun x : ℝ => (x : ℂ)) (S.damped_center h)
    have hy' : ‖y - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      rw [hcenter, sub_zero]
      have hyNorm : ‖y‖ < S.stateRadius / 2 := by
        simpa [Ω, Metric.mem_ball, dist_zero_right] using hy
      exact lt_trans hyNorm
        (half_lt_self S.stateRadius_positive)
    exact S.larger_room
      (mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1)
      (mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1)
      y p.2.2.2.2 hprof.1 hprof.2 hy'
      (lt_trans hx.2.2.2 (half_lt_self S.parameterRadius_positive))
  have hGa : ∀ s ∈ Icc (0 : ℝ) 1,
      AnalyticOnNhd ℂ (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ => G q.1 s q.2) D := by
    intro s hs q hq
    have hprofL : AnalyticOnNhd ℂ
        (fun x : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ =>
          mixedComplexProfiles S.left x.1.1.1 x.1.1.2 (s : ℂ) x.1.2.1) D :=
      analyticOnNhd_mixedStraight_profiles S.left hleftSlope hLga hEga (s : ℂ)
    have hprofR : AnalyticOnNhd ℂ
        (fun x : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ =>
          mixedComplexProfiles S.right x.1.1.1 x.1.1.2 (1 - (s : ℂ)) x.1.2.2.1) D :=
      analyticOnNhd_mixedStraight_profiles S.right hrightSlope hLga hHga (1 - (s : ℂ))
    have hetaVar : AnalyticOnNhd ℂ
        (fun x : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ => x.1.2.2.2.2) D := hetaGa
    have harg : AnalyticOnNhd ℂ
        (fun x : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ =>
          mixedStraightArgument x.1 s x.2) D := by
      change AnalyticOnNhd ℂ (fun x => Fin.append
        (Fin.append (Fin.append
          (mixedComplexProfiles S.left x.1.1.1 x.1.1.2 (s : ℂ) x.1.2.1)
          (mixedComplexProfiles S.right x.1.1.1 x.1.1.2 (1 - (s : ℂ)) x.1.2.2.1))
          (fun _ : Fin 1 => x.2)) x.1.2.2.2.2) D
      exact analyticOnNhd_mixedStraight_append
        (analyticOnNhd_mixedStraight_append
          (analyticOnNhd_mixedStraight_append hprofL hprofR) hstateVec) hetaVar
    have hvalue : AnalyticAt ℂ
        (fun x : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ =>
          S.field.value (mixedStraightArgument x.1 s x.2)) q := by
      have hfieldAt := S.field.analytic (mixedStraightArgument q.1 s q.2)
        (hargMap q.1 hq.1 s hs q.2 hq.2)
      exact AnalyticAt.comp (g := S.field.value)
        (f := fun x : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ =>
          mixedStraightArgument x.1 s x.2) (x := q) hfieldAt (harg q hq)
    change AnalyticAt ℂ
      (fun x : ((ℂ × ℂ) × MixedCoefficientPoint S) × ℂ =>
        x.1.1.1 * S.field.value (mixedStraightArgument x.1 s x.2)) q
    exact (hLga q hq).mul hvalue
  let D2 := U ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ω)
  have hLcont : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => q.1.1.1) D2 := by
    fun_prop
  have hWcont : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => q.1.1.2) D2 := by
    fun_prop
  have hEcont : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => q.1.2.1) D2 := by
    fun_prop
  have hHcont : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => q.1.2.2.1) D2 := by
    fun_prop
  have htimeL : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => (q.2.1 : ℂ)) D2 := by
    fun_prop
  have htimeR : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => 1 - (q.2.1 : ℂ)) D2 := by
    fun_prop
  have hEprofCont : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) =>
        mixedComplexProfiles S.left q.1.1.1 q.1.1.2 (q.2.1 : ℂ) q.1.2.1) D2 :=
    continuousOn_mixedStraight_profiles S.left hleftSlope
      (L := fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => q.1.1.1)
      (W := fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => q.1.1.2)
      (t := fun q => (q.2.1 : ℂ)) (E := fun q => q.1.2.1) hLcont htimeL hEcont
  have hHprofCont : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) =>
        mixedComplexProfiles S.right q.1.1.1 q.1.1.2 (1 - (q.2.1 : ℂ)) q.1.2.2.1) D2 :=
    continuousOn_mixedStraight_profiles S.right hrightSlope
      (L := fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => q.1.1.1)
      (W := fun q => q.1.1.2) (t := fun q => 1 - (q.2.1 : ℂ))
      (E := fun q => q.1.2.2.1) hLcont htimeR hHcont
  have hstateVecCont : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => fun _ : Fin 1 => q.2.2) D2 := by
    refine continuousOn_pi.mpr fun i => ?_
    fun_prop
  have hetaCont : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) => q.1.2.2.2.2) D2 := by
    fun_prop
  have hargCont : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) =>
        mixedStraightArgument q.1 q.2.1 q.2.2) D2 := by
    change ContinuousOn (fun q => Fin.append
      (Fin.append (Fin.append
        (mixedComplexProfiles S.left q.1.1.1 q.1.1.2 (q.2.1 : ℂ) q.1.2.1)
        (mixedComplexProfiles S.right q.1.1.1 q.1.1.2 (1 - (q.2.1 : ℂ)) q.1.2.2.1))
        (fun _ : Fin 1 => q.2.2)) q.1.2.2.2.2) D2
    exact continuousOn_mixedStraight_append
      (continuousOn_mixedStraight_append
        (continuousOn_mixedStraight_append hEprofCont hHprofCont) hstateVecCont) hetaCont
  have hargContMap : ∀ q ∈ D2, mixedStraightArgument q.1 q.2.1 q.2.2 ∈ S.field.domain := by
    intro q hq
    exact hargMap q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2
  have hfieldCont : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) =>
        S.field.value (mixedStraightArgument q.1 q.2.1 q.2.2)) D2 :=
    S.field.analytic.continuousOn.comp hargCont hargContMap
  have hGc : ContinuousOn
      (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℝ × ℂ) =>
        G q.1 q.2.1 q.2.2) D2 := by
    change ContinuousOn (fun q => q.1.1.1 *
      S.field.value (mixedStraightArgument q.1 q.2.1 q.2.2)) D2
    exact hLcont.mul hfieldCont
  have hM : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ‖G p s y‖ ≤ M p s := by
    intro p hp s hs y hy
    have hvalue := (hEst p hp s hs y hy y hy).1
    change ‖p.1.1 * S.field.value (mixedStraightArgument p s y)‖ ≤ M p s
    rw [norm_mul]
    calc
      ‖p.1.1‖ * ‖S.field.value (mixedStraightArgument p s y)‖ ≤
          ‖p.1.1‖ * (2 * S.field.bound * r p s / S.profileRadius) :=
            mul_le_mul_of_nonneg_left hvalue (norm_nonneg _)
      _ = M p s := by dsimp [M]; ring
  have hLip : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ∀ y' ∈ Ω,
      ‖G p s y - G p s y'‖ ≤ Λ p s * ‖y - y'‖ := by
    intro p hp s hs y hy y' hy'
    have hvalue := (hEst p hp s hs y hy y' hy').2
    change ‖p.1.1 * S.field.value (mixedStraightArgument p s y) -
      p.1.1 * S.field.value (mixedStraightArgument p s y')‖ ≤ Λ p s * ‖y - y'‖
    rw [← mul_sub, norm_mul]
    calc
      ‖p.1.1‖ * ‖S.field.value (mixedStraightArgument p s y) -
          S.field.value (mixedStraightArgument p s y')‖ ≤
          ‖p.1.1‖ *
            (4 * S.field.bound * r p s / (S.profileRadius * S.stateRadius) * ‖y - y'‖) :=
          mul_le_mul_of_nonneg_left hvalue (norm_nonneg _)
      _ = Λ p s * ‖y - y'‖ := by dsimp [Λ]; ring
  have hMi : ∀ p ∈ U, IntervalIntegrable (M p) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, M p s ≤ ρ := by
    intro p hp
    have hclock := mixedStraight_clock_conditions hp.1
    have hRpos : 0 < p.1.1.re := lt_trans hT hclock.1
    have hnorm : ‖p.1.1‖ ≤ 19 * p.1.1.re := hclock.2.1.le
    have hMcont : Continuous (M p) := by dsimp [M, r]; fun_prop
    have hMint : IntervalIntegrable (M p) volume 0 1 := hMcont.intervalIntegrable 0 1
    let Kₘ : ℝ := 4 * S.field.bound * a / S.profileRadius * ‖p.1.1‖
    have hMfun : (fun s => M p s) = fun s => Kₘ * pairExp p s := by
      funext s
      dsimp [M, r, pairExp, Kₘ]
      ring
    have hPair0 := mixedStraight_integral_decay_pair
      (f := S.fastLower) (r := p.1.1.re) S.fastLower_positive hRpos
    have hPair : ∫ s in (0 : ℝ)..1, pairExp p s ≤
        2 / (S.fastLower * p.1.1.re) := by
      have hEq : (fun s => pairExp p s) = fun s =>
          Real.exp (-(S.fastLower * p.1.1.re * s)) +
            Real.exp (-(S.fastLower * p.1.1.re * (1 - s))) := by
        funext s
        simp only [pairExp]
        congr 1 <;> ring
      rw [hEq]
      exact hPair0
    have hcoefM : 0 ≤ 4 * S.field.bound * a / S.profileRadius := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le) ha.le
      · exact S.profileRadius_positive.le
    have hKpos : 0 ≤ Kₘ := by dsimp [Kₘ]; exact mul_nonneg hcoefM (norm_nonneg _)
    have hKle : Kₘ ≤ (4 * S.field.bound * a / S.profileRadius) * (19 * p.1.1.re) := by
      dsimp [Kₘ]
      exact mul_le_mul_of_nonneg_left hnorm hcoefM
    have hmassFactor : 0 ≤ 2 / (S.fastLower * p.1.1.re) :=
      div_nonneg (by norm_num) (mul_pos S.fastLower_positive hRpos).le
    refine ⟨hMint, ?_⟩
    calc
      ∫ s in (0 : ℝ)..1, M p s = Kₘ * ∫ s in (0 : ℝ)..1, pairExp p s := by
        rw [hMfun, intervalIntegral.integral_const_mul]
      _ ≤ Kₘ * (2 / (S.fastLower * p.1.1.re)) :=
        mul_le_mul_of_nonneg_left hPair hKpos
      _ ≤ ((4 * S.field.bound * a / S.profileRadius) * (19 * p.1.1.re)) *
            (2 / (S.fastLower * p.1.1.re)) :=
        mul_le_mul_of_nonneg_right hKle hmassFactor
      _ = 152 * S.field.bound * a / (S.profileRadius * S.fastLower) := by
        field_simp [S.profileRadius_positive.ne', S.fastLower_positive.ne', hRpos.ne']
        ring
      _ ≤ S.stateRadius / 8 := (mixedStraight_amplitude_bounds S).1
      _ = ρ := by rfl
  have hLi : ∀ p ∈ U, IntervalIntegrable (Λ p) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, Λ p s ≤ 1 / 2 := by
    intro p hp
    have hclock := mixedStraight_clock_conditions hp.1
    have hRpos : 0 < p.1.1.re := lt_trans hT hclock.1
    have hnorm : ‖p.1.1‖ ≤ 19 * p.1.1.re := hclock.2.1.le
    have hΛcont : Continuous (Λ p) := by dsimp [Λ, r]; fun_prop
    have hΛint : IntervalIntegrable (Λ p) volume 0 1 := hΛcont.intervalIntegrable 0 1
    let Kₗ : ℝ := 8 * S.field.bound * a / (S.profileRadius * S.stateRadius) * ‖p.1.1‖
    have hΛfun : (fun s => Λ p s) = fun s => Kₗ * pairExp p s := by
      funext s
      dsimp [Λ, r, pairExp, Kₗ]
      ring
    have hPair0 := mixedStraight_integral_decay_pair
      (f := S.fastLower) (r := p.1.1.re) S.fastLower_positive hRpos
    have hPair : ∫ s in (0 : ℝ)..1, pairExp p s ≤
        2 / (S.fastLower * p.1.1.re) := by
      have hEq : (fun s => pairExp p s) = fun s =>
          Real.exp (-(S.fastLower * p.1.1.re * s)) +
            Real.exp (-(S.fastLower * p.1.1.re * (1 - s))) := by
        funext s
        simp only [pairExp]
        congr 1 <;> ring
      rw [hEq]
      exact hPair0
    have hcoefL : 0 ≤ 8 * S.field.bound * a / (S.profileRadius * S.stateRadius) := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le) ha.le
      · exact (mul_pos S.profileRadius_positive S.stateRadius_positive).le
    have hKpos : 0 ≤ Kₗ := by dsimp [Kₗ]; exact mul_nonneg hcoefL (norm_nonneg _)
    have hKle : Kₗ ≤
        (8 * S.field.bound * a / (S.profileRadius * S.stateRadius)) * (19 * p.1.1.re) := by
      dsimp [Kₗ]
      exact mul_le_mul_of_nonneg_left hnorm hcoefL
    have hmassFactor : 0 ≤ 2 / (S.fastLower * p.1.1.re) :=
      div_nonneg (by norm_num) (mul_pos S.fastLower_positive hRpos).le
    refine ⟨hΛint, ?_⟩
    calc
      ∫ s in (0 : ℝ)..1, Λ p s = Kₗ * ∫ s in (0 : ℝ)..1, pairExp p s := by
        rw [hΛfun, intervalIntegral.integral_const_mul]
      _ ≤ Kₗ * (2 / (S.fastLower * p.1.1.re)) :=
        mul_le_mul_of_nonneg_left hPair hKpos
      _ ≤ ((8 * S.field.bound * a / (S.profileRadius * S.stateRadius)) *
            (19 * p.1.1.re)) * (2 / (S.fastLower * p.1.1.re)) :=
        mul_le_mul_of_nonneg_right hKle hmassFactor
      _ = 304 * S.field.bound * a /
            (S.profileRadius * S.stateRadius * S.fastLower) := by
        field_simp [S.profileRadius_positive.ne', S.stateRadius_positive.ne',
          S.fastLower_positive.ne', hRpos.ne']
        ring
      _ ≤ 1 / 2 := (mixedStraight_amplitude_bounds S).2
  obtain ⟨u, huA, huC, huProp, huReal⟩ :=
    exists_analytic_propagated_volterra hU hΩ hy₀ hlam hlamre hGa hGc hρ hball hM hLip hMi hLi
  have huHalf : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ‖u p s‖ < S.stateRadius / 2 := by
    intro p hp s hs
    change p ∈ mixedFastStraightClocks T 17 ×ˢ mixedFastOuterBox S at hp
    have hclock := mixedStraight_clock_conditions hp.1
    have hx := hp.2
    change ‖p.2.1‖ < 2 * a ∧ ‖p.2.2.1‖ < 2 * a ∧
      ‖p.2.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4 ∧
      ‖p.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2 at hx
    have hcenter : (S.stateCenter : ℂ) = 0 := by
      simpa using congrArg (fun x : ℝ => (x : ℂ)) (S.damped_center h)
    have hy₀norm : ‖y₀ p‖ < S.stateRadius / 4 := by
      simpa [y₀, hcenter] using hx.2.2.1
    have hWpos : 0 < (lam p).re := by dsimp [lam]; exact lt_trans hT hclock.2.2
    have hWtime : 0 ≤ (lam p * (s : ℂ)).re := by
      rw [Complex.re_mul_ofReal]
      exact mul_nonneg hWpos.le hs.1
    have hexp : ‖Complex.exp (-(lam p * (s : ℂ)))‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.neg_re]
      calc
        Real.exp (-((lam p * (s : ℂ)).re)) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (neg_nonpos.mpr hWtime)
        _ = 1 := Real.exp_zero
    have hfree : ‖Complex.exp (-(lam p * (s : ℂ))) * y₀ p‖ ≤ ‖y₀ p‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hexp
    have hdev := (huProp p hp s hs).1
    calc
      ‖u p s‖ = ‖(u p s - Complex.exp (-(lam p * (s : ℂ))) * y₀ p) +
          Complex.exp (-(lam p * (s : ℂ))) * y₀ p‖ := by congr 1; ring
      _ ≤ ‖u p s - Complex.exp (-(lam p * (s : ℂ))) * y₀ p‖ +
          ‖Complex.exp (-(lam p * (s : ℂ))) * y₀ p‖ := norm_add_le _ _
      _ ≤ ρ + ‖y₀ p‖ := add_le_add hdev hfree
      _ < S.stateRadius / 2 := by dsimp [ρ]; nlinarith [S.stateRadius_positive]
  refine ⟨u, huA, ?_, ?_, ?_⟩
  · exact huC
  · intro p hp
    refine ⟨?_, ?_⟩
    · have hz := (huProp p hp 0 ⟨le_rfl, zero_le_one⟩).2
      rw [intervalIntegral.integral_same] at hz
      simpa [y₀] using hz
    · intro τ hτ
      refine ⟨huHalf p hp τ hτ, ?_⟩
      have hGcP : ContinuousOn (fun q : ℝ × ℂ => G p q.1 q.2)
          (Icc (0 : ℝ) 1 ×ˢ Ω) := by
        have hmap : ContinuousOn (fun q : ℝ × ℂ => (p, q))
            (Icc (0 : ℝ) 1 ×ˢ Ω) := continuousOn_const.prodMk continuousOn_id
        have hmaps : MapsTo (fun q : ℝ × ℂ => (p, q))
            (Icc (0 : ℝ) 1 ×ˢ Ω) D2 := by
          rintro ⟨s, y⟩ ⟨hs, hy⟩
          exact ⟨hp, hs, hy⟩
        exact hGc.comp hmap hmaps
      have hucontP : ContinuousOn (fun s : ℝ => u p s) (Icc (0 : ℝ) 1) := by
        have hmap : ContinuousOn (fun s : ℝ => (p, s)) (Icc (0 : ℝ) 1) :=
          continuousOn_const.prodMk continuousOn_id
        exact huC.comp hmap (fun s hs => ⟨hp, hs⟩)
      have huΩ : ∀ s ∈ Icc (0 : ℝ) 1, u p s ∈ Ω := by
        intro s hs
        have huNorm : ‖u p s‖ < S.stateRadius / 2 := huHalf p hp s hs
        simpa [Ω, Metric.mem_ball, dist_zero_right] using huNorm
      have huEq : ∀ s ∈ Icc (0 : ℝ) 1,
          u p s = Complex.exp (-(lam p * (s : ℂ))) * y₀ p +
            ∫ σ in (0 : ℝ)..s, Complex.exp (-(lam p * ((s - σ) : ℝ))) * G p σ (u p σ) := by
        intro s hs
        simpa [lam, y₀, G] using (huProp p hp s hs).2
      have hderiv := mixedStraight_propagated_derivative hGcP hucontP huΩ huEq τ hτ
      simpa [lam, G, mixedStraightG, mixedStraightArgument, mixedFastField] using hderiv
  · intro p hp hLreal hWreal hEreal hHreal hzreal hetaReal
    have hGreal : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, y.im = 0 → (G p s y).im = 0 := by
      intro s hs y hy hyreal
      have hstime : (s : ℂ).im = 0 := Complex.ofReal_im s
      have hrightTime : (1 - (s : ℂ)).im = 0 := by
        have hcast : 1 - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast <;> ring
        rw [hcast]
        exact Complex.ofReal_im (1 - s)
      have hleftIm := mixedStraight_profiles_im_zero S.left hleftSlope
        (W := p.1.2) hLreal hstime hEreal
      have hrightIm := mixedStraight_profiles_im_zero S.right hrightSlope
        (W := p.1.2) hLreal hrightTime hHreal
      let Ereal : Space S.left.count := fun j =>
        (mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1 j).re
      let Hreal : Space S.right.count := fun j =>
        (mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1 j).re
      let Zreal : Space 1 := fun _ => y.re
      let ηreal : Space S.ordinaryDimension := fun j => (p.2.2.2.2 j).re
      have hEcomplex : complexify Ereal =
          mixedComplexProfiles S.left p.1.1 p.1.2 (s : ℂ) p.2.1 := by
        ext j
        apply Complex.ext
        · rfl
        · simp [Ereal, complexify, hleftIm j]
      have hHcomplex : complexify Hreal =
          mixedComplexProfiles S.right p.1.1 p.1.2 (1 - (s : ℂ)) p.2.2.1 := by
        ext j
        apply Complex.ext
        · rfl
        · simp [Hreal, complexify, hrightIm j]
      have hZcomplex : complexify Zreal = (fun _ : Fin 1 => y) := by
        ext j
        apply Complex.ext
        · simp [Zreal, complexify]
        · simp [Zreal, complexify, hyreal]
      have hηcomplex : complexify ηreal = p.2.2.2.2 := by
        ext j
        apply Complex.ext
        · rfl
        · simp [ηreal, complexify, hetaReal j]
      have hArgEq : mixedStraightArgument p s y =
          complexify (Fin.append (Fin.append (Fin.append Ereal Hreal) Zreal) ηreal) := by
        unfold mixedStraightArgument
        rw [← hEcomplex, ← hHcomplex, ← hZcomplex, ← hηcomplex]
        rw [← mixedStraight_complexify_append, ← mixedStraight_complexify_append,
          ← mixedStraight_complexify_append]
      have hfieldIm :
          (S.field.value (mixedStraightArgument p s y)).im = 0 := by
        rw [hArgEq]
        have hargDomain :
            complexify (Fin.append (Fin.append (Fin.append Ereal Hreal) Zreal) ηreal) ∈
              S.field.domain := by
          have hdom := hargMap p hp s hs y hy
          rw [hArgEq] at hdom
          exact hdom
        exact S.field.real_values
          (Fin.append (Fin.append (Fin.append Ereal Hreal) Zreal) ηreal) hargDomain
      change (p.1.1 * S.field.value (mixedStraightArgument p s y)).im = 0
      simp [Complex.mul_im, hLreal, hfieldIm]
    intro τ hτ
    exact huReal p hp hWreal hzreal hGreal τ hτ

end Hilbert16.MixedLayers
