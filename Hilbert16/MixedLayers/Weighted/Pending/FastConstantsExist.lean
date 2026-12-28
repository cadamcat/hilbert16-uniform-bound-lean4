import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeDisk
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastEndpointDisk
import Hilbert16.MixedLayers.Weighted.Pending.FastEndpointGevrey
import Hilbert16.MixedLayers.Weighted.Pending.FastFinalDomination
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem norm_complexify_real' {q : ℕ} (x : Space q) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

private def mixedDirectionLinear' :
    MixedArguments S.left.count S.right.count S.ordinaryDimension →ₗ[ℝ]
      ((ℂ × ℂ) × MixedCoefficientPoint S) where
  toFun := mixedDirection
  map_add' := by
    intro x y
    rcases x with ⟨L, W, e, d, z, η⟩
    rcases y with ⟨L', W', e', d', z', η'⟩
    ext <;> simp [mixedDirection, complexify]
  map_smul' := by
    intro r x
    rcases x with ⟨L, W, e, d, z, η⟩
    ext <;> simp [mixedDirection, complexify]

private theorem mixedComplexLayout_complexify' (x : Space a) :
    mixedComplexLayout C (complexify x) = mixedDirection (C.layout x) := by
  classical
  have hx : x = ∑ j : Fin a, x j • (Pi.single j (1 : ℝ) : Space a) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    mixedComplexLayout C (complexify x) =
        ∑ j : Fin a, (x j : ℂ) • mixedDirection (C.layout (Pi.single j 1)) := rfl
    _ = mixedDirection (C.layout x) := by
      change (∑ j : Fin a, (x j : ℂ) • mixedDirection (C.layout (Pi.single j 1))) =
        mixedDirectionLinear' (C.layout x)
      conv_rhs => rw [hx]
      simp only [map_sum, map_smul]
      simp [mixedDirectionLinear']

private theorem continuous_mixedComplexLayout' : Continuous (mixedComplexLayout C) := by
  unfold mixedComplexLayout
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const

/-- At the real germ, the coefficient point of the fast chart data is the complexified layout of the
certificate's admitted arguments, and its four components lie strictly inside the certificate's sizes. -/
private theorem germ_coefficient_lt {A : PrimitiveFlagMap (.mixed S C) D} :
    ‖(fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ))).1‖ < C.amplitude ∧
      ‖(fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ))).2.1‖ < C.amplitude ∧
      ‖(fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ))).2.2.1 - (S.stateCenter : ℂ)‖ <
        C.inputRadius ∧
      ‖(fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ))).2.2.2 -
        complexify S.parameterCenter‖ < C.parameterSlack := by
  classical
  let x : Space (n + k) := Fin.append b (fun j => D.reference 0 (Fin.natAdd n j))
  have hx : x ∈ D.domain := by
    simp [RealFlagCoordinates.domain, x, D.ordinary_contains, D.reference_free]
  have hxK : A.arguments x ∈ K.domain := A.admitted x hx
  have hadm := (C.admitted (A.arguments x)).mp hxK
  have hadm' :
      0 < (C.layout (A.arguments x)).1 ∧ 0 < (C.layout (A.arguments x)).2.1 ∧
      (S.damped = false → (C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1 < C.maxSlope) ∧
      (∀ j, 0 < S.left.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j, 0 < S.right.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower / 2 <
        S.left.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower / 2 <
        S.right.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      ‖(C.layout (A.arguments x)).2.2.1‖ < C.amplitude ∧
      ‖(C.layout (A.arguments x)).2.2.2.1‖ < C.amplitude ∧
      |(C.layout (A.arguments x)).2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
      ‖(C.layout (A.arguments x)).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := hadm
  rcases hlay : C.layout (A.arguments x) with ⟨L, W, e, d, z, η⟩
  rw [hlay] at hadm'
  simp only at hadm'
  obtain ⟨_, _, _, _, _, _, _, he, hd, hz, hη⟩ := hadm'
  have hwithout : (PrimitiveCertificate.mixed S C).withoutClocks (A.arguments x) =
      C.layout.symm (0, 0, e, d, z, η) := by
    simp [PrimitiveCertificate.withoutClocks, hlay]
  have hbounded := A.bounded_identity x hx
  rw [hwithout] at hbounded
  have hbounded : C.layout.symm (0, 0, e, d, z, η) = A.boundedArguments b := by
    simpa [x] using hbounded
  have hlayout := congrArg C.layout hbounded
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hlayout
  have hb : b ∈ Metric.ball b (fastExtension D).radius :=
    Metric.mem_ball_self (fastExtension D).radius_positive
  have hvalues : (fun j => ((fastChartData A).bounded j).value (fun l => (b l : ℂ))) =
      complexify (A.boundedArguments b) := by
    funext j
    rw [show (fun l => (b l : ℂ)) = complexify b by rfl]
    simpa only [complexify] using (fastChartData A).bounded j |>.real_agreement b hb
  have hpt : fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ)) =
      (complexify e, complexify d, (z : ℂ), complexify η) := by
    rw [fastCoefficientPoint, hvalues, mixedComplexLayout_complexify']
    rw [← hlayout]
    rfl
  rw [hpt]
  have hη' : complexify η - complexify S.parameterCenter = complexify (η - S.parameterCenter) := by
    funext j
    simp [complexify]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ‖complexify e‖ < C.amplitude
    rw [norm_complexify_real']
    exact he
  · show ‖complexify d‖ < C.amplitude
    rw [norm_complexify_real']
    exact hd
  · show ‖(z : ℂ) - (S.stateCenter : ℂ)‖ < C.inputRadius
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  · show ‖complexify η - complexify S.parameterCenter‖ < C.parameterSlack
    rw [hη', norm_complexify_real']
    exact hη

/-- The coefficient point of the chart data is continuous at the real germ. -/
private theorem fastCoefficient_continuousAt_germ {A : PrimitiveFlagMap (.mixed S C) D} :
    ContinuousAt (fun w => fastCoefficientPoint (fastChartData A) w) (fun j => (b j : ℂ)) := by
  have hval : ContinuousAt (fun w : ComplexSpace n => fun j : Fin a =>
      ((fastChartData A).bounded j).value w) (fun j => (b j : ℂ)) := by
    apply continuousAt_pi.2
    intro j
    have hdom : (fun j => (b j : ℂ)) ∈ ((fastChartData A).bounded j).domain :=
      ((fastChartData A).bounded j).ball_domain b
        (Metric.mem_ball_self (fastExtension D).radius_positive)
    exact (((fastChartData A).bounded j).analytic _ hdom).continuousAt
  unfold fastCoefficientPoint
  exact (continuous_snd.continuousAt).comp ((continuous_mixedComplexLayout' (C := C)).continuousAt.comp hval)

/-- The fast amplitudes of a coefficient point are small when both of its amplitude blocks are. -/
private theorem norm_fastAmplitudes_lt {r : ℝ} (hr : 0 < r) (pt : MixedCoefficientPoint S)
    (h1 : ‖pt.1‖ < r) (h2 : ‖pt.2.1‖ < r) : ‖fastAmplitudes pt‖ < r := by
  rw [pi_norm_lt_iff hr]
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [fastAmplitudes] using (norm_le_pi_norm pt.1 j).trans_lt h1
  · simpa [fastAmplitudes] using (norm_le_pi_norm pt.2.1 j).trans_lt h2

/-- A continuous function that is strictly below a bound at a point stays below it nearby. -/
private theorem eventually_lt_of_continuousAt' {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    {c : ℝ} (hf : ContinuousAt f x) (hx : f x < c) : ∀ᶠ y in nhds x, f y < c :=
  hf.eventually_lt continuousAt_const hx

/-- A uniform bound of the backgrounds on a closed ball inside their domain. -/
private theorem exists_background_bound {r : ℝ}
    (hsub : Metric.closedBall (fun j => (b j : ℂ)) r ⊆ (fastExtension D).domain) :
    ∃ M : ℝ, ∀ w ∈ Metric.closedBall (fun j => (b j : ℂ)) r, ∀ l,
      ‖(fastExtension D).background w l‖ ≤ M := by
  have hcont : ContinuousOn (fun w : ComplexSpace n => ∑ l, ‖(fastExtension D).background w l‖)
      (Metric.closedBall (fun j => (b j : ℂ)) r) := by
    apply continuousOn_finsetSum
    intro l _ w hw
    exact ((((fastExtension D).background_analytic l w (hsub hw)).continuousAt).norm).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hcont
  refine ⟨M, fun w hw l => ?_⟩
  have h1 : ‖(fastExtension D).background w l‖ ≤ ∑ l', ‖(fastExtension D).background w l'‖ :=
    Finset.single_le_sum (f := fun l' => ‖(fastExtension D).background w l'‖)
      (fun l' _ => norm_nonneg _) (Finset.mem_univ l)
  have h2 := hM w hw
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun l' _ => norm_nonneg _)] at h2
  exact h1.trans h2

/-- A strict bound at the real germ persists on a ball of radius `2 r`, and the ball of radius `4 r` lies in
the ordinary domain of the chart data. -/
private theorem exists_germ_radius {A : PrimitiveFlagMap (.mixed S C) D} (α σ π' : ℝ)
    (hgerm : ‖(fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ))).1‖ < α ∧
      ‖(fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ))).2.1‖ < α ∧
      ‖(fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ))).2.2.1 - (S.stateCenter : ℂ)‖ < σ ∧
      ‖(fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ))).2.2.2 -
        complexify S.parameterCenter‖ < π') :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (fun j => (b j : ℂ)) (4 * r) ⊆ (fastChartData A).ordinaryDomain ∧
      ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * r),
        ‖(fastCoefficientPoint (fastChartData A) w).1‖ < α ∧
        ‖(fastCoefficientPoint (fastChartData A) w).2.1‖ < α ∧
        ‖(fastCoefficientPoint (fastChartData A) w).2.2.1 - (S.stateCenter : ℂ)‖ < σ ∧
        ‖(fastCoefficientPoint (fastChartData A) w).2.2.2 - complexify S.parameterCenter‖ < π' := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_mixedChartData_ordinaryDomain (fastChartData A))
    _ (germ_mem_mixedChartData_ordinaryDomain (fastChartData A))
  have hP := fastCoefficient_continuousAt_germ (A := A)
  have c1 : ContinuousAt (fun w => ‖(fastCoefficientPoint (fastChartData A) w).1‖)
      (fun j => (b j : ℂ)) := hP.fst.norm
  have c2 : ContinuousAt (fun w => ‖(fastCoefficientPoint (fastChartData A) w).2.1‖)
      (fun j => (b j : ℂ)) := hP.snd.fst.norm
  have c3 : ContinuousAt (fun w => ‖(fastCoefficientPoint (fastChartData A) w).2.2.1 - (S.stateCenter : ℂ)‖)
      (fun j => (b j : ℂ)) := (hP.snd.snd.fst.sub continuousAt_const).norm
  have c4 : ContinuousAt (fun w => ‖(fastCoefficientPoint (fastChartData A) w).2.2.2 -
      complexify S.parameterCenter‖) (fun j => (b j : ℂ)) :=
    (hP.snd.snd.snd.sub continuousAt_const).norm
  have e1 := eventually_lt_of_continuousAt' c1 hgerm.1
  have e2 := eventually_lt_of_continuousAt' c2 hgerm.2.1
  have e3 := eventually_lt_of_continuousAt' c3 hgerm.2.2.1
  have e4 := eventually_lt_of_continuousAt' c4 hgerm.2.2.2
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  have hr : 0 < min (ε / 8) (δ / 2) := lt_min (div_pos hε (by norm_num)) (div_pos hδ (by norm_num))
  refine ⟨min (ε / 8) (δ / 2), hr, ?_, ?_⟩
  · intro w hw
    apply hball
    rw [Metric.mem_ball] at hw ⊢
    have h8 : min (ε / 8) (δ / 2) ≤ ε / 8 := min_le_left _ _
    linarith
  · intro w hw
    rw [Metric.mem_ball] at hw
    have h2 : min (ε / 8) (δ / 2) ≤ δ / 2 := min_le_right _ _
    exact hδball (by linarith)

/-- The constants of the fast-damping pre-chart exist. Source: `08-mixed.tex:791–815,1138–1183`. -/
theorem exists_mixedFastConstants (h : S.damped = true) (G : MixedTreeCoefficients S)
    (Φ : MixedFastChartLibrary S) (hC : (mixedDampedSize G Φ).Compatible C)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    Nonempty (MixedFastConstants g Φ) := by
  classical
  obtain ⟨K₁, hK₁, hgev⟩ := fastEndpoint_gevrey h G Φ
  obtain ⟨cD, hcD, hdisk⟩ := fastEndpointFactor_disk h G Φ
  obtain ⟨Kf, hKf, hfinal⟩ := exists_fastFinal_domination (A := A) g
  have hsc : S.stateCenter = 0 := S.damped_center h
  obtain ⟨hCA, hCI, hCP⟩ := hC
  have hCA' : C.amplitude ≤ (mixedDampedSize G Φ).amplitude := hCA
  have hCI' : C.inputRadius ≤ (mixedDampedSize G Φ).inputRadius := hCI
  have hCP' : C.parameterSlack ≤ (mixedDampedSize G Φ).parameterRadius := hCP
  obtain ⟨g1, g2, g3, g4⟩ := germ_coefficient_lt (A := A)
  obtain ⟨r, hr, hball4, hcov⟩ := exists_germ_radius (A := A)
    (mixedDampedSize G Φ).amplitude (mixedDampedSize G Φ).inputRadius
    (mixedDampedSize G Φ).parameterRadius
    ⟨g1.trans_le hCA', g2.trans_le hCA', g3.trans_le hCI', g4.trans_le hCP'⟩
  have hAmp := (mixedDampedSize G Φ).amplitude_positive
  have hIn := (mixedDampedSize G Φ).input_positive
  have hPar := (mixedDampedSize G Φ).parameter_positive
  have hf0 := mixedRoomFraction_pos (mixedRoomData S)
  have hf1 := mixedRoomFraction_le (mixedRoomData S)
  have hfle : mixedRoomFraction (mixedRoomData S) ≤ 1 := hf1.trans (by norm_num)
  have hAD : (mixedDampedSize G Φ).amplitude = mixedRoomFraction (mixedRoomData S) *
      min (min G.amplitude Φ.amplitude) (mixedFastPassageAmplitude (mixedRoomData S)) := rfl
  have hID : (mixedDampedSize G Φ).inputRadius = mixedRoomFraction (mixedRoomData S) *
      min G.inputRadius Φ.stateRadius := rfl
  have hPD : (mixedDampedSize G Φ).parameterRadius = mixedRoomFraction (mixedRoomData S) *
      min G.parameterRadius Φ.parameterRadius := rfl
  have hmA0 : 0 ≤ min (min G.amplitude Φ.amplitude) (mixedFastPassageAmplitude (mixedRoomData S)) :=
    le_min (le_min G.amplitude_positive.le Φ.amplitude_positive.le)
      (mixedFastPassageAmplitude_pos S).le
  have hmI0 : 0 ≤ min G.inputRadius Φ.stateRadius := le_min G.input_positive.le Φ.state_positive.le
  have hmP0 : 0 ≤ min G.parameterRadius Φ.parameterRadius :=
    le_min G.parameter_positive.le Φ.parameter_positive.le
  have hmA : min (min G.amplitude Φ.amplitude) (mixedFastPassageAmplitude (mixedRoomData S)) ≤
      Φ.amplitude := (min_le_left _ _).trans (min_le_right _ _)
  have hmI : min G.inputRadius Φ.stateRadius ≤ Φ.stateRadius := min_le_right _ _
  have hmP : min G.parameterRadius Φ.parameterRadius ≤ Φ.parameterRadius := min_le_right _ _
  have hdomE : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (4 * r), w ∈ (fastExtension D).domain := by
    intro w hw
    have hw' := hball4 hw
    unfold MixedChartData.ordinaryDomain at hw'
    exact hw'.1.1.1
  obtain ⟨Mbg, hMbg⟩ := exists_background_bound (r := 2 * r) (fun w hw =>
    hdomE w (Metric.closedBall_subset_ball (show 2 * r < 4 * r by linarith) hw))
  have hL0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hL1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  obtain ⟨cut, hcut⟩ : ∃ c : ℝ, c = g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * Mbg) / 4096 :=
    ⟨_, rfl⟩
  have hcut_pos : 0 < cut := by
    rw [hcut]
    exact div_pos (mul_pos (div_pos hL1 hL0) (Real.exp_pos _)) (by norm_num)
  obtain ⟨gv, hgv⟩ : ∃ x : ℝ, x = 64 * cut / K₁ := ⟨_, rfl⟩
  have hgv_pos : 0 < gv := by
    rw [hgv]
    exact div_pos (mul_pos (by norm_num) hcut_pos) hK₁
  have hgv_small : gv * K₁ ≤ 64 * cut := by
    rw [hgv]
    exact le_of_eq (div_mul_cancel₀ _ hK₁.ne')
  obtain ⟨T, hT⟩ : ∃ T : ℝ,
      T = 1 + ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) :=
    ⟨_, rfl⟩
  have hTnn : 0 ≤ ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) :=
    Finset.sum_nonneg fun s _ => by positivity
  have hTpos : 0 < T := by rw [hT]; linarith
  have hTne : T ≠ 0 := hTpos.ne'
  obtain ⟨sl, hsl⟩ : ∃ x : ℝ, x = min (1 / 16 : ℝ) (1 / (8 * T)) := ⟨_, rfl⟩
  have hsl_pos : 0 < sl := by
    rw [hsl]
    exact lt_min (by norm_num) (div_pos one_pos (by linarith))
  have hsl_le : sl ≤ 1 / 16 := by
    rw [hsl]
    exact min_le_left _ _
  have hsl_small : sl * (1 + ∑ s : FastSlotIndex g,
      (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) ≤ 1 / 8 := by
    rw [← hT, hsl]
    calc min (1 / 16 : ℝ) (1 / (8 * T)) * T ≤ (1 / (8 * T)) * T :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hTpos.le
      _ = 1 / 8 := by field_simp
  have hstate : ∀ w : ComplexSpace n,
      ‖(fastCoefficientPoint (fastChartData A) w).2.2.1 - (S.stateCenter : ℂ)‖ <
        (mixedDampedSize G Φ).inputRadius →
      ‖(fastCoefficientPoint (fastChartData A) w).2.2.1‖ < (mixedDampedSize G Φ).inputRadius := by
    intro w hw
    rw [hsc] at hw
    simpa using hw
  have hcoverAll : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * r),
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) w)‖ < (mixedDampedSize G Φ).amplitude ∧
      ‖(fastCoefficientPoint (fastChartData A) w).2.2.1‖ < (mixedDampedSize G Φ).inputRadius ∧
      ‖(fastCoefficientPoint (fastChartData A) w).2.2.2 - complexify S.parameterCenter‖ <
        (mixedDampedSize G Φ).parameterRadius := by
    intro w hw
    obtain ⟨c1, c2, c3, c4⟩ := hcov w hw
    exact ⟨norm_fastAmplitudes_lt hAmp _ c1 c2, hstate w c3, c4⟩
  obtain ⟨box, hboxdef⟩ : ∃ B : Set (ComplexSpace n),
      B = ((fastChartData A).restrict r hr).ordinaryDomain ∩
        Metric.ball (fun j => (b j : ℂ)) (r / 2) := ⟨_, rfl⟩
  have hboxw : ∀ w ∈ box, w ∈ ((fastChartData A).restrict r hr).ordinaryDomain ∧
      w ∈ Metric.ball (fun j => (b j : ℂ)) (r / 2) := by
    intro w hw
    rw [hboxdef] at hw
    exact hw
  have hboxball : ∀ w ∈ box, w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * r) := fun w hw =>
    Metric.ball_subset_ball (by linarith) (hboxw w hw).2
  have hgerm_ord : (fun j => (b j : ℂ)) ∈ (fastChartData A).ordinaryDomain :=
    germ_mem_mixedChartData_ordinaryDomain (fastChartData A)
  have hbox_open : IsOpen box := by
    rw [hboxdef]
    exact (isOpen_mixedChartData_ordinaryDomain _).inter Metric.isOpen_ball
  have hgerm_box : (fun j => (b j : ℂ)) ∈ box := by
    rw [hboxdef]
    exact ⟨(MixedChartData.mem_restrict_ordinaryDomain (fastChartData A) r hr).2
      ⟨hgerm_ord, Metric.mem_ball_self hr⟩, Metric.mem_ball_self (half_pos hr)⟩
  have hbox_sub : box ⊆ ((fastChartData A).restrict r hr).ordinaryDomain ∩
      Metric.ball (fun j => (b j : ℂ)) r :=
    fun w hw => ⟨(hboxw w hw).1, Metric.ball_subset_ball (by linarith) (hboxw w hw).2⟩
  have hbox_inner : box ⊆ Metric.ball (fun j => (b j : ℂ)) (r / 2) := fun w hw => (hboxw w hw).2
  have hbox_bg : ∀ w ∈ box, ∀ l, ‖(fastExtension D).background w l‖ ≤ Mbg := fun w hw l =>
    hMbg w (Metric.ball_subset_closedBall (hboxball w hw)) l
  exact ⟨{ radius := r
           radius_pos := hr
           ball_inside := hball4
           box := box
           box_open := hbox_open
           germ_mem_box := hgerm_box
           box_sub := hbox_sub
           box_inner := hbox_inner
           backgroundBound := Mbg
           box_background := hbox_bg
           ball_background := fun w hw l => hMbg w hw l
           cutoff := cut
           cutoff_pos := hcut_pos
           cutoff_small := by rw [hcut]; exact le_of_eq (by ring)
           gevrey := gv
           gevrey_pos := hgv_pos
           slot := sl
           slot_pos := hsl_pos
           slot_le := hsl_le
           slot_small := hsl_small
           amplitude := (mixedDampedSize G Φ).amplitude
           amplitude_pos := hAmp
           amplitude_le := by
             rw [hAD]
             nlinarith [mul_nonneg (sub_nonneg.2 hf1) hmA0]
           state := (mixedDampedSize G Φ).inputRadius
           state_pos := hIn
           state_le := by
             rw [hID]
             nlinarith [mul_nonneg (sub_nonneg.2 hf1) hmI0]
           parameter := (mixedDampedSize G Φ).parameterRadius
           parameter_pos := hPar
           parameter_le := by
             rw [hPD]
             nlinarith [mul_nonneg (sub_nonneg.2 hf1) hmP0]
           amplitude_cover := fun w hw => (hcoverAll w (hboxball w hw)).1
           state_cover := fun w hw => (hcoverAll w (hboxball w hw)).2.1
           parameter_cover := fun w hw => (hcoverAll w (hboxball w hw)).2.2
           amplitude_passage := by
             rw [hAD]
             exact (mul_le_of_le_one_left hmA0 hfle).trans (min_le_right _ _)
           ball_cover := hcoverAll
           finalConstant := Kf
           finalConstant_pos := hKf
           final_dominates := hfinal
           gevreyRate := K₁
           gevreyRate_pos := hK₁
           endpoint_gevrey := by
             intro degree R hR
             obtain ⟨maj, hmaj0, hsum, hrest⟩ := hgev degree R hR
             refine ⟨maj, hmaj0, hsum, ?_⟩
             intro ell q μ v η hv hη
             have hy : (v, η) ∈ fastEndpointOrdinaryRoom S
                 (2 * (mixedDampedSize G Φ).inputRadius)
                 (2 * (mixedDampedSize G Φ).parameterRadius) := by
               simp only [fastEndpointOrdinaryRoom, Set.mem_setOf_eq, hsc, Complex.ofReal_zero,
                 sub_zero]
               exact ⟨hv, hη⟩
             exact (hrest ell q μ).2 (v, η) hy
           endpoint_analytic := by
             intro degree ell q μ
             obtain ⟨maj, -, -, hrest⟩ := hgev degree 1 le_rfl
             have hset : {v : FastEndpointOrdinaryPoint S |
                 ‖v.1‖ < 2 * (mixedDampedSize G Φ).inputRadius ∧
                 ‖v.2 - complexify S.parameterCenter‖ < 2 * (mixedDampedSize G Φ).parameterRadius} =
                 fastEndpointOrdinaryRoom S (2 * (mixedDampedSize G Φ).inputRadius)
                   (2 * (mixedDampedSize G Φ).parameterRadius) := by
               ext v
               simp only [fastEndpointOrdinaryRoom, Set.mem_setOf_eq, hsc, Complex.ofReal_zero,
                 sub_zero]
             rw [hset]
             exact (hrest ell q μ).1
           diskRadius := fun _ => cD
           diskRadius_pos := fun _ => hcD
           endpoint_disk := hdisk
           gevrey_small := hgv_small
           damped := h } ⟩

end Hilbert16.MixedLayers
