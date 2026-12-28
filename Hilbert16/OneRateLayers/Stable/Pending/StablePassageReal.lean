import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.RealClockSector
import Hilbert16.OneRateLayers.Stable.PassageFields
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The complexified stable passage at real arguments
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma stableComplexify_append {m n : ℕ} (x : Space m) (y : Space n) :
    complexify (Fin.append x y) = Fin.append (complexify x) (complexify y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [complexify]

private lemma stableNorm_complexify {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

private lemma stableNorm_complexify_sub {n : ℕ} (x y : Space n) :
    ‖complexify x - complexify y‖ = ‖x - y‖ := by
  have h : complexify x - complexify y = complexify (x - y) := by
    ext j
    simp [complexify]
  rw [h, stableNorm_complexify]

private lemma stableField_value_ofReal {n : ℕ} (F : BoundedAnalyticField n) (x : Space n)
    (hx : complexify x ∈ F.domain) :
    F.value (complexify x) = (F.realValue x : ℂ) := by
  have him := F.real_values x hx
  apply Complex.ext
  · rfl
  · exact him

private lemma stableVolterra_hasDerivWithinAt_Ici {G u : ℝ → ℂ} {y₀ : ℂ}
    (hGc : ContinuousOn G (Icc (0 : ℝ) 1))
    (hue : ∀ t ∈ Icc (0 : ℝ) 1,
      u t = y₀ + ∫ σ in (0 : ℝ)..t, G σ) :
    ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt u (G t) (Ici t) t := by
  intro t ht
  have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  haveI : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨htI⟩
  have hInt : HasDerivWithinAt (fun s => ∫ σ in (0 : ℝ)..s, G σ) (G t) (Icc 0 1) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hGc.mono (Icc_subset_Icc_right htI.2)).intervalIntegrable_of_Icc htI.1)
      (hGc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hGc t htI)
  have hIcc : HasDerivWithinAt u (G t) (Icc 0 1) t :=
    (hInt.const_add y₀).congr hue (hue t htI)
  refine hIcc.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio 1, isOpen_Iio.mem_nhds ht.2,
      fun s hs => ⟨ht.1.trans hs.2, hs.1.le⟩⟩

private theorem stableComplexField_lipschitzOn_closedBall (S : StableSpec) {q : ℂ}
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {r : ℝ} (hr : r < S.stateRadius) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) {z z' : ℂ}
    (hz : ‖z‖ ≤ r) (hz' : ‖z'‖ ≤ r) :
    ‖stableComplexField S q t z η - stableComplexField S q t z' η‖ ≤
      (‖q‖ + 2 * S.field.bound / (S.stateRadius - r)) * ‖z - z'‖ := by
  let ψ : ℂ → ℂ := fun w => stableForcing S t w η
  let m : ℂ → ComplexSpace (1 + 1 + S.ordinaryDimension) := fun w =>
    Fin.append (Fin.append (fun _ : Fin 1 => (t : ℂ)) (fun _ : Fin 1 => w)) η
  let ρ : ℝ := (S.stateRadius - r) / 2
  let C : ℝ := 2 * S.field.bound / (S.stateRadius - r)
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hroom : ∀ w ∈ Metric.ball (0 : ℂ) S.stateRadius, m w ∈ S.field.domain := by
    intro w hw
    have htime : ∃ s ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) - (s : ℂ)‖ < S.timeSlack :=
      ⟨t, ht, by simpa using S.timeSlack_positive⟩
    rw [mem_ball_zero_iff] at hw
    exact S.larger_room (t : ℂ) w η htime hw hη
  have hψan : ∀ w ∈ Metric.ball (0 : ℂ) S.stateRadius, AnalyticAt ℂ ψ w := by
    intro w hw
    have hfield := S.field.analytic (m w) (hroom w hw)
    have h1 : AnalyticAt ℂ (fun _ : ℂ => fun _ : Fin 1 => (t : ℂ)) w := analyticAt_const
    have h2 : AnalyticAt ℂ (fun v : ℂ => fun _ : Fin 1 => v) w := by
      apply analyticAt_pi_iff.mpr
      intro _
      exact analyticAt_id
    have h3 : AnalyticAt ℂ
        (fun v : ℂ => Fin.append (fun _ : Fin 1 => (t : ℂ)) (fun _ : Fin 1 => v)) w := by
      apply analyticAt_pi_iff.mpr
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp h1) j
      · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp h2) j
    have h4 : AnalyticAt ℂ (fun _ : ℂ => η) w := analyticAt_const
    have hm : AnalyticAt ℂ m w := by
      apply analyticAt_pi_iff.mpr
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp h3) j
      · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp h4) j
    exact hfield.comp hm
  have hψdiff : ∀ w ∈ Metric.ball (0 : ℂ) S.stateRadius, DifferentiableAt ℂ ψ w :=
    fun w hw => (hψan w hw).differentiableAt
  have hψbound : ∀ w ∈ Metric.ball (0 : ℂ) S.stateRadius, ‖ψ w‖ ≤ S.field.bound := by
    intro w hw
    exact S.field.bounded (m w) (hroom w hw)
  have hsub : ∀ w ∈ Metric.closedBall (0 : ℂ) r,
      Metric.closedBall w ρ ⊆ Metric.ball (0 : ℂ) S.stateRadius := by
    intro w hw v hv
    rw [mem_closedBall_zero_iff] at hw
    rw [Metric.mem_closedBall] at hv
    rw [mem_ball_zero_iff]
    calc
      ‖v‖ = dist v 0 := (dist_zero_right _).symm
      _ ≤ dist v w + dist w 0 := dist_triangle _ _ _
      _ ≤ ρ + r := add_le_add hv (by simpa [dist_zero_right] using hw)
      _ < S.stateRadius := by dsimp [ρ]; linarith
  have hderiv : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖deriv ψ w‖ ≤ C := by
    intro w hw
    have hd : DiffContOnCl ℂ ψ (Metric.ball w ρ) := by
      have hdiff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) S.stateRadius) := by
        intro v hv
        exact (hψdiff v hv).differentiableWithinAt
      have hclosure : closure (Metric.ball w ρ) ⊆ Metric.ball (0 : ℂ) S.stateRadius := by
        rw [closure_ball _ hρ.ne']
        exact hsub w hw
      exact (hdiff.mono hclosure).diffContOnCl
    have hsphere : ∀ v ∈ Metric.sphere w ρ, ‖ψ v‖ ≤ S.field.bound := by
      intro v hv
      exact hψbound v (hsub w hw (Metric.sphere_subset_closedBall hv))
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd hsphere
    have hC : S.field.bound / ρ = C := by
      dsimp [ρ, C]
      field_simp [ne_of_gt (sub_pos.mpr hr)]
    calc ‖deriv ψ w‖ ≤ S.field.bound / ρ := hc
      _ = C := hC
  have hψlip : ‖ψ z - ψ z'‖ ≤ C * ‖z - z'‖ := by
    have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) r) := convex_closedBall 0 r
    have hzd : z ∈ Metric.closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]
      exact hz
    have hz'd : z' ∈ Metric.closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]
      exact hz'
    have hdiff : ∀ w ∈ Metric.closedBall (0 : ℂ) r, DifferentiableAt ℂ ψ w := by
      intro w hw
      have hcenter : w ∈ Metric.closedBall w ρ := by
        rw [Metric.mem_closedBall]
        simp [hρ.le]
      exact hψdiff w (hsub w hw hcenter)
    exact hconv.norm_image_sub_le_of_norm_deriv_le hdiff hderiv hz'd hzd
  have hlin : ‖(-q * z) - (-q * z')‖ = ‖q‖ * ‖z - z'‖ := by
    have heq : (-q * z) - (-q * z') = -q * (z - z') := by ring
    rw [heq, norm_mul, norm_neg]
  have hdecomp : stableComplexField S q t z η - stableComplexField S q t z' η =
      ((-q * z) - (-q * z')) + (ψ z - ψ z') := by
    simp [stableComplexField, stableForcing, ψ]
    ring
  rw [hdecomp]
  calc
    ‖((-q * z) - (-q * z')) + (ψ z - ψ z')‖ ≤
        ‖(-q * z) - (-q * z')‖ + ‖ψ z - ψ z'‖ := norm_add_le _ _
    _ ≤ ‖q‖ * ‖z - z'‖ + C * ‖z - z'‖ := add_le_add (le_of_eq hlin) hψlip
    _ = (‖q‖ + 2 * S.field.bound / (S.stateRadius - r)) * ‖z - z'‖ := by
      dsimp [C]
      ring

/- Proof sketch (`07-regular.tex:41–45,138–146`; model `layerPassage_real_identity`, `OneRateLayers/ComplexPassage.lean`,
with one straight segment and no rectification). Let `(q, v_in, η) := C.layout x`; `C.admitted` gives
`C.threshold < q`, `|v_in| < C.amplitude`, `‖η - S.parameterCenter‖ < C.parameterSlack`, so
`p := ((q : ℂ), (v_in : ℂ), complexify η)` lies in `clockSector T 3` (`real_mem_clockSector hT5`) times the doubled box
(`‖complexify η - complexify c‖ = ‖η - c‖`, proved as `norm_complexify_layer` in `ComplexPassage.lean`; `hCin`, `hCpar`). The real solution `y t := K.solution x t` has `y 0 = v_in`
(`K.solution_initial`, `C.input_identity`) and derivative `K.field (x, t, y t) = -q y t + S.field.realValue (…)`
(`C.field_identity`, `K.solution_room`) on `[0, 1]`; since the forcing is real at real points (`S.field.real_values`,
the room from `S.larger_room` and `C.trajectory_room`, `C.parameterSlack_small`), `(y t : ℂ)` solves
`z' = -q z + stableForcing S t z (complexify η)`. By `hue` and continuity of the integrand (FTC), `u p` solves the same
equation with the same initial value. Both stay in a closed ball `‖z‖ ≤ r < S.stateRadius` (`hus`; the image of
`[0, 1]` under `y` is compact inside `(-S.stateRadius, S.stateRadius)`), where the field is Lipschitz in `z` (Cauchy's
estimate with margin `S.stateRadius - r`, as in `rectField_lipschitz`), so `ODE_solution_unique_of_mem_Icc_right` gives
`u p t = y t` on `[0, 1]`; at `t = 1`, `K.transfer_identity`. -/
/-- A solution of the complexified stable equation on the clock sector and the doubled box agrees at real arguments with
the actual transfer of every kernel whose certificate fits the rooms. Source: `07-regular.tex:41–45,138–146`. -/
theorem stablePassage_real_identity {S : StableSpec} {T inputRadius parameterRadius : ℝ} (hT5 : 5 ≤ T)
    {u : ℂ × StableBoundedPoint S → ℝ → ℂ}
    (huc : ContinuousOn (fun x : (ℂ × StableBoundedPoint S) × ℝ => u x.1 x.2)
      ((clockSector T 3 ×ˢ stableBoundedBox S (2 * inputRadius) (2 * parameterRadius)) ×ˢ Icc 0 1))
    (hue : ∀ p ∈ clockSector T 3 ×ˢ stableBoundedBox S (2 * inputRadius) (2 * parameterRadius),
      ∀ τ ∈ Icc (0 : ℝ) 1, u p τ = p.2.1 + ∫ σ in (0 : ℝ)..τ, stableComplexField S p.1 σ (u p σ) p.2.2)
    (hus : ∀ p ∈ clockSector T 3 ×ˢ stableBoundedBox S (2 * inputRadius) (2 * parameterRadius),
      ∀ τ ∈ Icc (0 : ℝ) 1, ‖u p τ‖ < S.stateRadius / 2)
    {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S) (hCT : T < C.threshold)
    (hCin : C.amplitude ≤ inputRadius) (hCpar : C.parameterSlack ≤ parameterRadius)
    (x : Space a) (hx : x ∈ K.domain) :
    (K.transfer x : ℂ) = u ((stableClock C x : ℂ), stableBoundedArguments C x) 1 := by
  rcases hL : C.layout x with ⟨q, v, η⟩
  have hadm := C.admitted x
  rw [hL] at hadm
  obtain ⟨hqC, hvC, hηC⟩ := hadm.mp hx
  have hinput : K.input x = v := by
    simpa [hL] using C.input_identity x hx
  have hqT : T < q := lt_trans hCT hqC
  have hinputRadius : 0 < inputRadius := lt_of_lt_of_le C.amplitude_positive hCin
  have hparameterRadius : 0 < parameterRadius := lt_of_lt_of_le C.parameterSlack_positive hCpar
  have hηroom : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    rw [stableNorm_complexify_sub]
    exact lt_trans hηC C.parameterSlack_small
  let p : ℂ × StableBoundedPoint S := ((q : ℂ), ((v : ℂ), complexify η))
  have hp : p ∈ clockSector T 3 ×ˢ stableBoundedBox S
      (2 * inputRadius) (2 * parameterRadius) := by
    refine ⟨real_mem_clockSector hT5 hqT, ?_⟩
    change ‖(v : ℂ)‖ < 2 * inputRadius ∧
      ‖complexify η - complexify S.parameterCenter‖ < 2 * parameterRadius
    constructor
    · rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    · rw [stableNorm_complexify_sub]
      calc
        ‖η - S.parameterCenter‖ < C.parameterSlack := hηC
        _ ≤ parameterRadius := hCpar
        _ < 2 * parameterRadius := by linarith
  let y : ℝ → ℂ := fun t => (K.solution x t : ℂ)
  have hKcont : ContinuousOn y (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (Complex.continuous_ofReal.continuousAt.comp
      (K.solution_derivative x hx t ht).continuousAt).continuousWithinAt
  have hKnormCont : ContinuousOn (fun t => ‖y t‖) (Icc (0 : ℝ) 1) := hKcont.norm
  obtain ⟨t₀, ht₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hKnormCont
  have hy₀bound : ‖y t₀‖ < S.stateRadius := by
    change ‖(K.solution x t₀ : ℂ)‖ < S.stateRadius
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact C.trajectory_room x hx t₀ ht₀
  let r : ℝ := max (S.stateRadius / 2) ‖y t₀‖
  have hr : r < S.stateRadius := max_lt (by linarith [S.stateRadius_positive]) hy₀bound
  have hKbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖y t‖ ≤ r := by
    intro t ht
    exact (hmax ht).trans (le_max_right _ _)
  let G : ℝ → ℂ → ℂ := fun t z => stableComplexField S (q : ℂ) t z (complexify η)
  have hUcont : ContinuousOn (u p) (Icc (0 : ℝ) 1) := by
    exact huc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hp, ht⟩)
  have hargBuild : Continuous (fun z : ℝ × ℂ =>
      Fin.append (Fin.append (fun _ : Fin 1 => (z.1 : ℂ)) (fun _ : Fin 1 => z.2))
        (complexify η)) := by
    fun_prop
  have hargsCont : ContinuousOn (fun t : ℝ =>
      Fin.append (Fin.append (fun _ : Fin 1 => (t : ℂ)) (fun _ : Fin 1 => u p t))
        (complexify η)) (Icc 0 1) := by
    exact hargBuild.continuousOn.comp (continuousOn_id.prodMk hUcont)
      (fun _ _ => Set.mem_univ _)
  have hargsMem : ∀ t ∈ Icc (0 : ℝ) 1,
      Fin.append (Fin.append (fun _ : Fin 1 => (t : ℂ)) (fun _ : Fin 1 => u p t))
        (complexify η) ∈ S.field.domain := by
    intro t ht
    have htime : ∃ s ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) - (s : ℂ)‖ < S.timeSlack :=
      ⟨t, ht, by simpa using S.timeSlack_positive⟩
    have huRoom : ‖u p t‖ < S.stateRadius := by
      have h := hus p hp t ht
      linarith [S.stateRadius_positive]
    exact S.larger_room (t : ℂ) (u p t) (complexify η) htime huRoom hηroom
  have hforceCont : ContinuousOn
      (fun t : ℝ => S.field.value
        (Fin.append (Fin.append (fun _ : Fin 1 => (t : ℂ)) (fun _ : Fin 1 => u p t))
          (complexify η))) (Icc 0 1) :=
    S.field.analytic.continuousOn.comp hargsCont hargsMem
  have hGcont : ContinuousOn (fun t => G t (u p t)) (Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun t => -(q : ℂ) * u p t + S.field.value
      (Fin.append (Fin.append (fun _ : Fin 1 => (t : ℂ)) (fun _ : Fin 1 => u p t))
        (complexify η))) (Icc 0 1)
    exact (continuousOn_const.mul hUcont).add hforceCont
  have hUeq : ∀ t ∈ Icc (0 : ℝ) 1,
      u p t = (v : ℂ) + ∫ σ in (0 : ℝ)..t, G σ (u p σ) := by
    intro t ht
    simpa [G] using (hue p hp t ht)
  have hUderiv := stableVolterra_hasDerivWithinAt_Ici hGcont hUeq
  have hstartK : K.solution x 0 = v := by
    calc
      K.solution x 0 = K.input x := K.solution_initial x hx
      _ = v := by simpa [hL] using C.input_identity x hx
  have hy0 : y 0 = (v : ℂ) := by simp [y, hstartK]
  have hU0 : u p 0 = (v : ℂ) := by
    have h := hue p hp 0 ⟨le_rfl, zero_le_one⟩
    simpa [G] using h
  have hstart : u p 0 = y 0 := hU0.trans hy0.symm
  have hUball : ∀ t ∈ Ico (0 : ℝ) 1, u p t ∈ Metric.closedBall (0 : ℂ) r := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    have h := hus p hp t (Ico_subset_Icc_self ht)
    exact (le_of_lt h).trans (le_max_left _ _)
  have hYball : ∀ t ∈ Ico (0 : ℝ) 1, y t ∈ Metric.closedBall (0 : ℂ) r := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact hKbound t (Ico_subset_Icc_self ht)
  have hKderiv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt y (G t (y t)) (Ici t) t := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    let realArgs : Space (1 + 1 + S.ordinaryDimension) :=
      Fin.append (Fin.append (fun _ : Fin 1 => t)
        (fun _ : Fin 1 => K.solution x t)) η
    let complexArgs : ComplexSpace (1 + 1 + S.ordinaryDimension) :=
      Fin.append (Fin.append (fun _ : Fin 1 => (t : ℂ))
        (fun _ : Fin 1 => y t)) (complexify η)
    have hcomplexArgs : complexify realArgs = complexArgs := by
      dsimp only [realArgs, complexArgs, y]
      rw [stableComplexify_append, stableComplexify_append]
      rfl
    have htime : ∃ s ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) - (s : ℂ)‖ < S.timeSlack :=
      ⟨t, htI, by simpa using S.timeSlack_positive⟩
    have hyRoom : ‖y t‖ < S.stateRadius := by
      change ‖(K.solution x t : ℂ)‖ < S.stateRadius
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact C.trajectory_room x hx t htI
    have hfieldDom : complexArgs ∈ S.field.domain := by
      exact S.larger_room (t : ℂ) (y t) (complexify η) htime hyRoom hηroom
    have hfieldValue := stableField_value_ofReal S.field realArgs (by
      rw [hcomplexArgs]
      exact hfieldDom)
    have hfieldR : K.field (x, t, K.solution x t) =
        -q * K.solution x t + S.field.realValue realArgs := by
      simpa [hL, realArgs] using
        (C.field_identity x t (K.solution x t) (K.solution_room x hx t htI) hx)
    have hfieldC : (K.field (x, t, K.solution x t) : ℂ) = G t (y t) := by
      change (K.field (x, t, K.solution x t) : ℂ) =
        stableComplexField S (q : ℂ) t (y t) (complexify η)
      rw [hfieldR, stableComplexField_eq]
      change ((-q * K.solution x t + S.field.realValue realArgs : ℝ) : ℂ) =
        -(q : ℂ) * y t + S.field.value complexArgs
      push_cast
      rw [← hfieldValue, ← hcomplexArgs]
    have hderiv := (K.solution_derivative x hx t htI).ofReal_comp
    have hderiv' : HasDerivAt y (G t (y t)) t := by
      simpa only [y, hfieldC, G] using hderiv
    exact hderiv'.hasDerivWithinAt
  let L : ℝ := ‖(q : ℂ)‖ + 2 * S.field.bound / (S.stateRadius - r)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖G t (u p t) - G t (y t)‖ ≤ L * ‖u p t - y t‖ := by
    intro t ht
    have huNorm : ‖u p t‖ ≤ r := by
      have h := hUball t ht
      rwa [mem_closedBall_zero_iff] at h
    have hyNorm : ‖y t‖ ≤ r := by
      have h := hYball t ht
      rwa [mem_closedBall_zero_iff] at h
    have h := stableComplexField_lipschitzOn_closedBall (S := S) (q := (q : ℂ))
      (η := complexify η) hηroom hr t
      (Ico_subset_Icc_self ht) huNorm hyNorm
    simpa [G, L] using h
  have hdiffZero : (fun t => u p t - y t) 0 = 0 := by simp [hstart]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hUcont.sub hKcont)
    (fun t ht => (hUderiv t ht).sub (hKderiv t ht)) hdiffZero hbound
  have hEnd : u p 1 = y 1 := by
    have h := hzero 1 ⟨zero_le_one, le_rfl⟩
    exact sub_eq_zero.mp h
  rw [K.transfer_identity x hx]
  simpa [p, stableClock, stableBoundedArguments, hL, y] using hEnd.symm

end Hilbert16.OneRateLayers
