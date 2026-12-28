import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.Weighted.Pending.FastFieldEstimates
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonSides
import Hilbert16.MixedLayers.Weighted.Pending.FastProfileBound
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def IsSideSol (S : MixedSpec) (L W : ℂ) (x : MixedCoefficientPoint S) (ta tb : ℂ)
    (z : ℝ → ℂ) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, ‖z τ‖ < S.stateRadius / 2 ∧
    HasDerivWithinAt z ((tb - ta) *
      mixedFastFieldC S L W (ta + (τ : ℂ) * (tb - ta)) (z τ) x) (Icc 0 1) τ

private theorem mixedFast_side_solution_unique {S : MixedSpec} (h : S.damped = true) {L W : ℂ}
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S) {ta tb : ℂ}
    (hft : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ (L * (ta + (τ : ℂ) * (tb - ta))).re ∧
      0 ≤ (L * (1 - (ta + (τ : ℂ) * (tb - ta)))).re)
    {z₁ z₂ : ℝ → ℂ} (hz₁ : IsSideSol S L W x ta tb z₁) (hz₂ : IsSideSol S L W x ta tb z₂)
    (hz0 : z₁ 0 = z₂ 0) :
    ∀ τ ∈ Icc (0 : ℝ) 1, z₁ τ = z₂ τ := by
  rcases hx with ⟨hx1, hx2, _, hx4⟩
  let r : ℝ := 2 * mixedFastPassageAmplitude (mixedRoomData S)
  have hr : 0 < r := by
    dsimp [r]
    exact mul_pos zero_lt_two (mixedFastPassageAmplitude_pos S)
  have hrp : r ≤ S.profileRadius / 2 := by
    have := mixedFastPassageAmplitude_le S
    dsimp [r]
    linarith
  let Cg : ℝ := 4 * S.field.bound * r / (S.profileRadius * S.stateRadius)
  have hCg : 0 ≤ Cg := by
    dsimp [Cg]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le) hr.le)
      (mul_nonneg S.profileRadius_positive.le S.stateRadius_positive.le)
  let K : ℝ := ‖tb - ta‖ * (‖W‖ + ‖L‖ * Cg)
  have hK : 0 ≤ K := by positivity [hCg]
  let Ω : Set ℂ := Metric.ball 0 (S.stateRadius / 2)
  let vf : ℝ → ℂ → ℂ := fun τ y =>
    (tb - ta) * mixedFastFieldC S L W (ta + (τ : ℂ) * (tb - ta)) y x
  have hvf : ∀ τ ∈ Icc (0 : ℝ) 1, LipschitzOnWith ⟨K, hK⟩ (vf τ) Ω := by
    intro τ hτ
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu u' hu'
    rw [dist_eq_norm, dist_eq_norm]
    change ‖vf τ u - vf τ u'‖ ≤ K * ‖u - u'‖
    have hu'lt : ‖u'‖ < S.stateRadius / 2 := by
      simpa [Ω, Metric.mem_ball, dist_zero_right] using hu'
    have hult : ‖u‖ < S.stateRadius / 2 := by
      simpa [Ω, Metric.mem_ball, dist_zero_right] using hu
    let t := ta + (τ : ℂ) * (tb - ta)
    obtain ⟨ht1, ht2⟩ := hft τ hτ
    have hprof := mixedComplexProfiles_norm_le h L W t ht1
    have hprof' := mixedComplexProfiles_norm_le h L W (1 - t) ht2
    have hexp1 : Real.exp (-(S.fastLower * (L * t).re)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [S.fastLower_positive, ht1])
    have hexp2 : Real.exp (-(S.fastLower * (L * (1 - t)).re)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [S.fastLower_positive, ht2])
    have hE : ‖mixedComplexProfiles S.left L W t x.1‖ ≤ r := by
      calc
        ‖mixedComplexProfiles S.left L W t x.1‖ ≤
            ‖x.1‖ * Real.exp (-(S.fastLower * (L * t).re)) := hprof.1 x.1
        _ ≤ ‖x.1‖ * 1 := mul_le_mul_of_nonneg_left hexp1 (norm_nonneg _)
        _ ≤ r := by dsimp [r]; linarith [hx1]
    have hH : ‖mixedComplexProfiles S.right L W (1 - t) x.2.1‖ ≤ r := by
      calc
        ‖mixedComplexProfiles S.right L W (1 - t) x.2.1‖ ≤
            ‖x.2.1‖ * Real.exp (-(S.fastLower * (L * (1 - t)).re)) := hprof'.2 x.2.1
        _ ≤ ‖x.2.1‖ * 1 := mul_le_mul_of_nonneg_left hexp2 (norm_nonneg _)
        _ ≤ r := by dsimp [r]; linarith [hx2]
    have hfield := (mixedFastField_estimates h hr hrp _ _ hE hH x.2.2.2 hx4 u u' hult hu'lt).2
    let G : ℂ → ℂ := fun y =>
      S.field.value (Fin.append (Fin.append (Fin.append
        (mixedComplexProfiles S.left L W t x.1)
        (mixedComplexProfiles S.right L W (1 - t) x.2.1))
        (fun _ : Fin 1 => y)) x.2.2.2)
    have hfield' : ‖mixedFastFieldC S L W t u x - mixedFastFieldC S L W t u' x‖ ≤
        (‖W‖ + ‖L‖ * Cg) * ‖u - u'‖ := by
      have hΔ : ‖G u - G u'‖ ≤ Cg * ‖u - u'‖ := by
        simpa [G, Cg] using hfield
      have hdecomp : mixedFastFieldC S L W t u x - mixedFastFieldC S L W t u' x =
          -W * (u - u') + L * (G u - G u') := by
        simp [mixedFastFieldC, G]
        ring
      rw [hdecomp]
      calc
        ‖-W * (u - u') + L * (G u - G u')‖ ≤
            ‖-W * (u - u')‖ + ‖L * (G u - G u')‖ := norm_add_le _ _
        _ = ‖W‖ * ‖u - u'‖ + ‖L‖ * ‖G u - G u'‖ := by
          rw [norm_mul, norm_neg, norm_mul]
        _ ≤ ‖W‖ * ‖u - u'‖ + ‖L‖ * (Cg * ‖u - u'‖) := by
          gcongr
        _ = (‖W‖ + ‖L‖ * Cg) * ‖u - u'‖ := by ring
    calc
      ‖vf τ u - vf τ u'‖ = ‖tb - ta‖ *
          ‖mixedFastFieldC S L W t u x - mixedFastFieldC S L W t u' x‖ := by
        simp [vf, t, norm_mul, ← mul_sub]
      _ ≤ ‖tb - ta‖ * ((‖W‖ + ‖L‖ * Cg) * ‖u - u'‖) :=
        mul_le_mul_of_nonneg_left hfield' (norm_nonneg _)
      _ = K * ‖u - u'‖ := by dsimp [K]; ring
  have hcont (f : ℝ → ℂ) (hf : IsSideSol S L W x ta tb f) : ContinuousOn f (Icc 0 1) :=
    fun τ hτ => (hf τ hτ).2.continuousWithinAt
  have hderiv (f : ℝ → ℂ) (hf : IsSideSol S L W x ta tb f) :
      ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (vf τ (f τ)) (Ici τ) τ := by
    intro τ hτ
    have hd := (hf τ (Ico_subset_Icc_self hτ)).2
    have hloc : Icc (0 : ℝ) 1 ∈ nhdsWithin τ (Ici τ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio 1, Iio_mem_nhds hτ.2, ?_⟩
      intro y hy
      rcases hy with ⟨hy1, hyt⟩
      exact ⟨hτ.1.trans hyt, hy1.le⟩
    simpa [vf] using hd.mono_of_mem_nhdsWithin hloc
  have hmem (f : ℝ → ℂ) (hf : IsSideSol S L W x ta tb f) :
      ∀ τ ∈ Ico (0 : ℝ) 1, f τ ∈ Ω := by
    intro τ hτ
    simpa [Ω, Metric.mem_ball, dist_zero_right] using (hf τ (Ico_subset_Icc_self hτ)).1
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (fun τ hτ => hvf τ (Ico_subset_Icc_self hτ)) (hcont z₁ hz₁) (hderiv z₁ hz₁)
    (hmem z₁ hz₁) (hcont z₂ hz₂) (hderiv z₂ hz₂) (hmem z₂ hz₂) hz0
  intro τ hτ
  exact huniq hτ

/- Proof sketch. For real clocks and real offsets the vertices `0 < t₁ = σ₁/L < t₂ = 1 - σ₂/L < 1` are real (`σ_k > 0`,
`2 (σ₁ + σ₂) < L`). The rescaled pieces `τ ↦ z (t_i + τ (t_{i+1} - t_i))` of the real-time solution solve the side equations with the
same initial values (chain rule for `HasDerivWithinAt` along an affine reparametrization of `Icc 0 1` onto `[t_i, t_{i+1}]`); by
uniqueness on each side (Lipschitz field in half the state disk, as in `mixedFast_polygon_solution_unique`) they equal `zp i`. At
`τ = 1` on the last side this is `z 1`. -/
/-- At real clocks with real offsets the polygon endpoint is the endpoint of every real-time solution in half the state disk.
Source: `08-mixed.tex:261–303`. -/
theorem mixedFast_polygon_real {S : MixedSpec} (h : S.damped = true) {L W : ℂ} (hL : L.im = 0) (hW : W.im = 0)
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S) {σ : ℂ × ℂ} (hσr : σ.1.im = 0 ∧ σ.2.im = 0)
    (hσ : MixedFastPolygonOK S L W σ) {zp : Fin 3 → ℝ → ℂ} (hzp : MixedFastPolygonSolution S L W x σ zp)
    (z : ℝ → ℂ) (hz0 : z 0 = x.2.2.1)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, ‖z t‖ < S.stateRadius / 2 ∧
      HasDerivWithinAt z (mixedFastField S L W t (z t) x) (Icc 0 1) t) :
    zp 2 1 = z 1 := by
  have hLreal : L = (L.re : ℂ) := by
    apply Complex.ext <;> simp [hL]
  have hWreal : W = (W.re : ℂ) := by
    apply Complex.ext <;> simp [hW]
  have hσ1real : σ.1 = (σ.1.re : ℂ) := by
    apply Complex.ext <;> simp [hσr.1]
  have hσ2real : σ.2 = (σ.2.re : ℂ) := by
    apply Complex.ext <;> simp [hσr.2]
  have hside := mixedFastPolygonOK_sides hσ
  rcases hσ with ⟨_, _, _, _, htilt1, htilt2, _, _, hwidth⟩
  have hσ1pos : 0 < σ.1.re := by nlinarith [abs_nonneg σ.1.im]
  have hσ2pos : 0 < σ.2.re := by nlinarith [abs_nonneg σ.2.im]
  have hLpos : 0 < L.re := by linarith
  let v : Fin 4 → ℝ := ![0, σ.1.re / L.re, 1 - σ.2.re / L.re, 1]
  have hv0 : v (0 : Fin 4) = 0 := by simp [v]
  have hv1 : v (1 : Fin 4) = σ.1.re / L.re := by simp [v]
  have hv2 : v (2 : Fin 4) = 1 - σ.2.re / L.re := by simp [v]
  have hv3 : v (3 : Fin 4) = 1 := by simp [v]
  have hvcomplex (j : Fin 4) : mixedFastPolygonVertex L σ j = (v j : ℂ) := by
    fin_cases j
    · change (0 : ℂ) = (v (0 : Fin 4) : ℂ)
      rw [hv0]
      simp
    · change σ.1 / L = (v (1 : Fin 4) : ℂ)
      calc
        σ.1 / L = (σ.1.re : ℂ) / (L.re : ℂ) := by
          rw [hσ1real, hLreal]
          simp
        _ = ((σ.1.re / L.re : ℝ) : ℂ) := by rw [← Complex.ofReal_div]
        _ = (v (1 : Fin 4) : ℂ) := by rw [hv1]
    · change 1 - σ.2 / L = (v (2 : Fin 4) : ℂ)
      calc
        1 - σ.2 / L = 1 - (σ.2.re : ℂ) / (L.re : ℂ) := by
          rw [hσ2real, hLreal]
          simp
        _ = ((1 - σ.2.re / L.re : ℝ) : ℂ) := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.ofReal_div]
        _ = (v (2 : Fin 4) : ℂ) := by rw [hv2]
    · change (1 : ℂ) = (v (3 : Fin 4) : ℂ)
      rw [hv3]
      simp
  have hvorder : ∀ i : Fin 3, v i.castSucc < v i.succ := by
    intro i
    fin_cases i
    · change 0 < σ.1.re / L.re
      exact div_pos hσ1pos hLpos
    · have hsum : σ.1.re + σ.2.re < L.re := by linarith
      have hdiv : (σ.1.re + σ.2.re) / L.re < 1 := (div_lt_one hLpos).2 hsum
      rw [add_div] at hdiv
      change σ.1.re / L.re < 1 - σ.2.re / L.re
      linarith
    · change 1 - σ.2.re / L.re < 1
      exact sub_lt_self _ (div_pos hσ2pos hLpos)
  have hvIcc : ∀ j : Fin 4, v j ∈ Icc (0 : ℝ) 1 := by
    intro j
    fin_cases j
    · exact ⟨le_rfl, zero_le_one⟩
    · constructor
      · change 0 ≤ σ.1.re / L.re
        exact (div_pos hσ1pos hLpos).le
      · have h₁ := hvorder (1 : Fin 3)
        change v 1 < v 2 at h₁
        rw [hv1, hv2] at h₁
        have h₂ := hvorder (2 : Fin 3)
        change v 2 < v 3 at h₂
        rw [hv2, hv3] at h₂
        change σ.1.re / L.re ≤ 1
        linarith
    · constructor
      · have h₀ := hvorder (0 : Fin 3)
        change v 0 < v 1 at h₀
        rw [hv0, hv1] at h₀
        have h₁ := hvorder (1 : Fin 3)
        change v 1 < v 2 at h₁
        rw [hv1, hv2] at h₁
        change 0 ≤ 1 - σ.2.re / L.re
        linarith
      · have h := hvorder (2 : Fin 3)
        change v 2 < v 3 at h
        rw [hv2, hv3] at h
        change 1 - σ.2.re / L.re ≤ 1
        linarith
    · exact ⟨zero_le_one, le_rfl⟩
  let seg : Fin 3 → ℝ → ℂ := fun i τ =>
    z (v i.castSucc + (v i.succ - v i.castSucc) * τ)
  have hseg_start (i : Fin 3) : seg i 0 = z (v i.castSucc) := by
    simp [seg]
  have hseg_end (i : Fin 3) : seg i 1 = z (v i.succ) := by
    dsimp [seg]
    congr 1
    ring
  have hseg (i : Fin 3) :
      ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖seg i τ‖ < S.stateRadius / 2 ∧
          HasDerivWithinAt (seg i)
            ((mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc) *
              mixedFastFieldC S L W
                (mixedFastPolygonVertex L σ i.castSucc + (τ : ℂ) *
                  (mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc))
                (seg i τ) x)
            (Icc 0 1) τ := by
    intro τ hτ
    let a := v i.castSucc
    let b := v i.succ
    let ρ := a + (b - a) * τ
    have ha : a ∈ Icc (0 : ℝ) 1 := by simpa [a] using hvIcc i.castSucc
    have hb : b ∈ Icc (0 : ℝ) 1 := by simpa [b] using hvIcc i.succ
    have hba : 0 < b - a := by
      dsimp [a, b]
      exact sub_pos.mpr (hvorder i)
    have ha0 : 0 ≤ a := ha.1
    have hb1 : b ≤ 1 := hb.2
    have hρ : ρ ∈ Icc (0 : ℝ) 1 := by
      constructor
      · dsimp [ρ]
        nlinarith [mul_nonneg hτ.1 hba.le, ha0]
      · dsimp [ρ]
        have hmul := mul_le_mul_of_nonneg_right hτ.2 hba.le
        nlinarith [hb1]
    constructor
    · exact (hz ρ hρ).1
    · have hφ : HasDerivWithinAt (fun s : ℝ => a + (b - a) * s) (b - a) (Icc 0 1) τ := by
        simpa using (((hasDerivAt_id τ).const_mul (b - a)).const_add a).hasDerivWithinAt
      have hmaps : MapsTo (fun s : ℝ => a + (b - a) * s) (Icc 0 1) (Icc 0 1) := by
        intro s hs
        constructor
        · dsimp
          nlinarith [mul_nonneg hba.le hs.1, ha0]
        · dsimp
          have hmul := mul_le_mul_of_nonneg_right hs.2 hba.le
          nlinarith [hb1]
      have hcomp := (hz ρ hρ).2.scomp τ hφ hmaps
      have hdelta : ((b - a : ℝ) : ℂ) =
          mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc := by
        rw [hvcomplex i.succ, hvcomplex i.castSucc]
        push_cast
        ring
      have htime : (ρ : ℂ) =
          mixedFastPolygonVertex L σ i.castSucc + (τ : ℂ) *
            (mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc) := by
        rw [hvcomplex i.succ, hvcomplex i.castSucc]
        dsimp [ρ, a, b]
        push_cast
        ring
      change HasDerivWithinAt (fun s : ℝ => z (a + (b - a) * s)) _ (Icc 0 1) τ at hcomp
      change HasDerivWithinAt (fun s : ℝ => z (a + (b - a) * s)) _ (Icc 0 1) τ
      refine hcomp.congr_deriv ?_
      rw [Complex.real_smul, hdelta, mixedFastField_eq_fieldC, htime]
  have hactual (i : Fin 3) :
      ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖zp i τ‖ < S.stateRadius / 2 ∧
          HasDerivWithinAt (zp i)
            ((mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc) *
              mixedFastFieldC S L W
                (mixedFastPolygonVertex L σ i.castSucc + (τ : ℂ) *
                  (mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc))
                (zp i τ) x)
            (Icc 0 1) τ := by
    intro τ hτ
    exact hzp.2.2.2 i τ hτ
  have heq0 : ∀ τ ∈ Icc (0 : ℝ) 1, zp 0 τ = seg 0 τ := by
    apply mixedFast_side_solution_unique h hx (hside 0).2.1
    · simpa [IsSideSol] using hactual 0
    · simpa [IsSideSol] using hseg 0
    · calc
        zp 0 0 = x.2.2.1 := hzp.1
        _ = z 0 := hz0.symm
        _ = seg 0 0 := by simp [seg, v]
  have heq1 : ∀ τ ∈ Icc (0 : ℝ) 1, zp 1 τ = seg 1 τ := by
    apply mixedFast_side_solution_unique h hx (hside 1).2.1
    · simpa [IsSideSol] using hactual 1
    · simpa [IsSideSol] using hseg 1
    · calc
        zp 1 0 = zp 0 1 := hzp.2.1
        _ = seg 0 1 := heq0 1 ⟨zero_le_one, le_rfl⟩
        _ = seg 1 0 := by rw [hseg_end, hseg_start]; rfl
  have heq2 : ∀ τ ∈ Icc (0 : ℝ) 1, zp 2 τ = seg 2 τ := by
    apply mixedFast_side_solution_unique h hx (hside 2).2.1
    · simpa [IsSideSol] using hactual 2
    · simpa [IsSideSol] using hseg 2
    · calc
        zp 2 0 = zp 1 1 := hzp.2.2.1
        _ = seg 1 1 := heq1 1 ⟨zero_le_one, le_rfl⟩
        _ = seg 2 0 := by rw [hseg_end, hseg_start]; rfl
  calc
    zp 2 1 = seg 2 1 := heq2 1 ⟨zero_le_one, le_rfl⟩
    _ = z 1 := by
      rw [hseg_end]
      simpa [v] using congrArg z (show v (2 : Fin 3).succ = 1 by norm_num [v])

end Hilbert16.MixedLayers
