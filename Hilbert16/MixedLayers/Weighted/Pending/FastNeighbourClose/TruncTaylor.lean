import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.Freeze
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.JointCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.RatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastTrueTruncationDiff
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Taylor coefficients of neighbouring truncations at a band point

After the bin transition the values of the bins `p` and `p + 1` differ only in the inverse-ratio truncation degree,
by at most `M₀ 2^{-Q_p}` (`fastValue_true_truncation_diff`) where the ratio is at least `600 ε 2^p`. At a band point
where the inverse slot is late, the Taylor coefficients in the extracted small arguments of the difference are bounded
by `M₁ (64 / r)^{|β|} 2^{-Q_p}`: Cauchy estimates in the extracted slots on the polydisc of radius `r / 64`, `r` the
slot radius, on which the ratio moves by at most `1/64` of its size. Source: `08-mixed.tex:1166–1183,1197–1210`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem nbt_smallTaylorCoeff_sub {p n : ℕ}
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ} {y : (Fin p → ℂ) × ComplexSpace n}
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun z => f z - g z) y β =
      smallTaylorCoeff f y β - smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  have hfun : (fun z => f z - g z) = f - g := by
    funext z
    rfl
  rw [hfun]
  rw [iteratedFDeriv_sub_apply (i := (multiIndexList β).length)
    (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)]
  simp only [ContinuousMultilinearMap.sub_apply, sub_div]

/-- Points with slots below `7/4` of the slot radius, coefficient points in the `5/4` rooms and the ratio unit above
its floor lie in the stage-true wide room of every bin. -/
theorem fastNeighbour_mem_wide_true {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hOrd : z.2 ∈ (fastChartData A).ordinaryDomain)
    (hunit : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.2‖)
    (hAmp : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) z.2)‖ ≤ 5 / 4 * κ.amplitude)
    (hState : ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.1‖ ≤ 5 / 4 * κ.state)
    (hParam : ‖(fastCoefficientPoint (fastChartData A) z.2).2.2.2 - complexify S.parameterCenter‖ ≤
      5 / 4 * κ.parameter)
    (hSlots : ∀ t, ‖z.1 t‖ ≤ 7 / 4 * κ.slot) :
    z ∈ fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := by
  have hsl := κ.slot_pos
  have hz2 : ∀ t, ‖z.1 t‖ ≤ 2 * κ.slot := fun t => (hSlots t).trans (by linarith)
  obtain ⟨hN, _⟩ := fastPoleRatio_corrections_small g Φ κ (fastExtension D) z.1 hz2 z.2
  have hu0 : g.ratioUnit (fastExtension D) z.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hunit
    linarith [κ.cutoff_pos]
  have hN0 : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t ≠ 0 := by
    intro h0
    have h1 : ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t = -1 := by
      linear_combination h0
    rw [h1, norm_neg, norm_one] at hN
    norm_num at hN
  refine ⟨hOrd, ?_, ?_, ?_, fun t => ?_, mul_ne_zero hu0 hN0, fun h => absurd h (by decide), hunit⟩
  · linarith [κ.amplitude_pos]
  · linarith [κ.state_pos]
  · linarith [κ.parameter_pos]
  · linarith [hSlots t]

set_option maxHeartbeats 1600000 in
/-- At a band point in the `5/4` rooms whose ratio is regular and at least `600 ε 2^p`, where the inverse slot is late,
the Taylor coefficients in the early small arguments of the stage-true values of the bins `p` and `p + 1` differ by
`M₁ (64 / r)^{|β|} 2^{-Q_p}`, `r` the slot radius. Source: `08-mixed.tex:1166–1183,1197–1210`. -/
theorem fastValue_trunc_diff_smallTaylorCoeff {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (ν : ℝ)
    (early : Fin (Fintype.card (FastSlotIndex g)) → Prop) [DecidablePred early]
    (hinv : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ β : Fin (Fintype.card (FastSlotIndex g)) → ℕ, (∀ t, β t ≠ 0 → early t) →
      ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ (fastChartData A).ordinaryDomain →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 5 / 4 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ ≤ 5 / 4 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ ≤ 5 / 4 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot) →
      (fastPoleRatio g (fastExtension D)).Regular y →
      600 * κ.cutoff * (2 : ℝ) ^ p ≤ ‖(fastPoleRatio g (fastExtension D)).value y‖ →
      ‖smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y β -
          smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true (p + 1)) y β‖ ≤
        M₁ * (64 / κ.slot) ^ (∑ t, β t) * (1 / 2) ^ fastGevreyDegree κ.gevrey p := by
  classical
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let Vclock := (ℂ × ℂ) × MixedCoefficientPoint S
  obtain ⟨M₀, hM₀, htrunc⟩ := fastValue_true_truncation_diff g Φ κ word ν
  obtain ⟨K₀, hK₀, hCauchy⟩ := fastTaylorFalse_jointCauchy C ([] : List (Fin a))
  refine ⟨K₀ * M₀, by positivity, ?_⟩
  intro β hβ p y hOrd hunit hAmp hState hParam hSlots hReg hbig
  have hsl := κ.slot_pos
  set r : ℝ := κ.slot / 64 with hr_def
  have hr : 0 < r := by positivity
  set Q : ℕ := fastGevreyDegree κ.gevrey p with hQ
  set Wp := fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  set Wq := fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true (p + 1)
  have hWp : IsOpen Wp :=
    fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  have hWq : IsOpen Wq :=
    fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true (p + 1)
  have hAp := fastValue_analytic_wide g Φ κ word ν true p
  have hAq := fastValue_analytic_wide g Φ κ word ν true (p + 1)
  let freeze : X → X := fun x => ((fun t => if early t then x.1 t else y.1 t), x.2)
  have hfreeze_y : freeze y = y := by
    apply Prod.ext
    · funext t
      simp [freeze]
    · rfl
  have hfreezeAna : ∀ x : X, AnalyticAt ℂ freeze x := by
    intro x
    have hslot : AnalyticAt ℂ (fun x' : X => fun t => if early t then x'.1 t else y.1 t) x := by
      apply analyticAt_pi_iff.mpr
      intro t
      by_cases ht : early t
      · simp only [ht, ite_true]
        exact ((ContinuousLinearMap.proj t).comp
          (ContinuousLinearMap.fst ℂ (Fin (Fintype.card (FastSlotIndex g)) → ℂ) (ComplexSpace n))).analyticAt x
      · simp only [ht, ite_false]
        exact analyticAt_const
    exact hslot.prod analyticAt_snd
  have hfreezeCont : Continuous freeze := continuous_iff_continuousAt.mpr fun x => (hfreezeAna x).continuousAt
  let V : Set (X × Vclock) := {q | freeze q.1 ∈ Wp ∩ Wq}
  have hVopen : IsOpen V := (hWp.inter hWq).preimage (hfreezeCont.comp continuous_fst)
  let f : X × Vclock → ℂ := fun q =>
    fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p (freeze q.1) -
      fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true (p + 1) (freeze q.1)
  have hf : AnalyticOnNhd ℂ f V := by
    intro q hq
    have h1 : AnalyticAt ℂ (fun q : X × Vclock => freeze q.1) q := (hfreezeAna q.1).comp analyticAt_fst
    exact (AnalyticAt.comp (f := fun q : X × Vclock => freeze q.1) (hAp _ hq.1) h1).sub
      (AnalyticAt.comp (f := fun q : X × Vclock => freeze q.1) (hAq _ hq.2) h1)
  set Bnd : ℝ := M₀ * (1 / 2) ^ Q with hBnd
  have hboxBound : ∀ x : X, x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
      ∀ v : Vclock, ‖v‖ < r → (x, v) ∈ V ∧ ‖f (x, v)‖ ≤ Bnd := by
    intro x hxOrd hxSlots _v _hv
    set z : Fin (Fintype.card (FastSlotIndex g)) → ℂ := fun t => if early t then x.1 t else y.1 t with hz
    have hfr : freeze x = (z, y.2) := Prod.ext rfl hxOrd
    have hzy : ∀ t, ‖z t - y.1 t‖ ≤ r := by
      intro t
      by_cases ht : early t
      · simp only [hz, ht, if_true]; exact hxSlots t
      · simp only [hz, ht, if_false, sub_self, norm_zero]; exact hr.le
    have hzslot : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot := by
      intro t
      have h1 := norm_le_norm_add_norm_sub' (z t) (y.1 t)
      have h2 := hzy t
      have h3 := hSlots t
      rw [hr_def] at h2
      linarith
    have hmemp := fastNeighbour_mem_wide_true g Φ κ ν p (z, y.2) hOrd hunit hAmp hState hParam hzslot
    have hmemq := fastNeighbour_mem_wide_true g Φ κ ν (p + 1) (z, y.2) hOrd hunit hAmp hState hParam hzslot
    refine ⟨by show freeze x ∈ Wp ∩ Wq; rw [hfr]; exact ⟨hmemp, hmemq⟩, ?_⟩
    -- the ratio at the perturbed point
    have hy2 : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := fun t => (hSlots t).trans (by linarith)
    have hz2 : ∀ t, ‖z t‖ ≤ 2 * κ.slot := fun t => (hzslot t).trans (by linarith)
    have hzinv : z (fastPoleRatio g (fastExtension D)).inverseSlot =
        y.1 (fastPoleRatio g (fastExtension D)).inverseSlot := by
      simp only [hz, hinv, if_false]
    obtain ⟨_hregz, hmot⟩ := fastTaylorFalse_ratio_motion g Φ κ y.1 z y.2 hy2 hz2 hzinv hReg
    have hzyn : ‖z - y.1‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.le).mpr hzy
    set Cy := (fastPoleRatio g (fastExtension D)).value y with hCy
    set Cz := (fastPoleRatio g (fastExtension D)).value (z, y.2) with hCz
    have hmot' : ‖Cz - Cy‖ ≤ ‖Cy‖ / 64 := by
      refine hmot.trans ?_
      rw [div_le_div_iff₀ hsl (by norm_num)]
      calc ‖Cy‖ * ‖z - y.1‖ * 64 ≤ ‖Cy‖ * r * 64 := by gcongr
        _ = ‖Cy‖ * κ.slot := by rw [hr_def]; ring
    have hCzlo : 63 / 64 * ‖Cy‖ ≤ ‖Cz‖ := by
      have := norm_sub_norm_le Cy Cz
      rw [norm_sub_rev] at this
      linarith
    have hT0 : 0 < (2 : ℝ) ^ p := by positivity
    have hcut := κ.cutoff_pos
    have hCzpos : 0 < ‖Cz‖ := by
      have : 0 < 600 * κ.cutoff * (2 : ℝ) ^ p := by positivity
      linarith
    have hQq : (fastGevreyDegree κ.gevrey (p + 1) : ℝ) ≤ κ.gevrey * (2 * 2 ^ p) := by
      have h1 : (2 : ℝ) ^ (p + 1) = 2 * 2 ^ p := by
        rw [zpow_add₀ two_ne_zero, zpow_one]; ring
      have := Nat.floor_le (a := κ.gevrey * (2 : ℝ) ^ (p + 1)) (by have := κ.gevrey_pos; positivity)
      unfold fastGevreyDegree
      rw [← h1]; exact this
    have hgev : (fastGevreyDegree κ.gevrey (p + 1) : ℝ) * κ.gevreyRate * ‖Cz⁻¹‖ ≤ 5 / 12 := by
      rw [norm_inv]
      have hgs := κ.gevrey_small
      have hrate := κ.gevreyRate_pos
      have h1 : (fastGevreyDegree κ.gevrey (p + 1) : ℝ) * κ.gevreyRate ≤ 128 * κ.cutoff * 2 ^ p := by
        calc (fastGevreyDegree κ.gevrey (p + 1) : ℝ) * κ.gevreyRate ≤ κ.gevrey * (2 * 2 ^ p) * κ.gevreyRate := by
              gcongr
          _ = 2 * 2 ^ p * (κ.gevrey * κ.gevreyRate) := by ring
          _ ≤ 2 * 2 ^ p * (64 * κ.cutoff) := by gcongr
          _ = 128 * κ.cutoff * 2 ^ p := by ring
      have h2 : 63 / 64 * (600 * κ.cutoff * 2 ^ p) ≤ ‖Cz‖ := by
        calc 63 / 64 * (600 * κ.cutoff * 2 ^ p) ≤ 63 / 64 * ‖Cy‖ := by gcongr
          _ ≤ ‖Cz‖ := hCzlo
      rw [← div_eq_mul_inv, div_le_iff₀ hCzpos]
      nlinarith [mul_pos hcut hT0]
    have hval := htrunc p (p + 1) (z, y.2) (by omega) hOrd (by linarith [κ.amplitude_pos])
      (by linarith [κ.state_pos]) (by linarith [κ.parameter_pos]) hzslot hunit hgev
    show ‖fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p (freeze x) -
      fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true (p + 1) (freeze x)‖ ≤ Bnd
    rw [hfr]
    exact hval
  have hcoef := hCauchy (Fintype.card (FastSlotIndex g)) n f V hVopen hf y r Bnd hr hboxBound β
  change ‖smallTaylorCoeff (fun x =>
      fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p (freeze x) -
        fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true (p + 1) (freeze x)) y β‖ ≤ _ at hcoef
  have hymem : y ∈ Wp ∩ Wq := by
    have h := (hboxBound y rfl (fun t => by simpa using hr.le) 0 (by simpa using hr)).1
    change freeze y ∈ Wp ∩ Wq at h
    rwa [hfreeze_y] at h
  have hValueF := hAp y hymem.1
  have hValueT := hAq y hymem.2
  have hValueFf : AnalyticAt ℂ (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p
      (freeze x)) y := by
    have := hValueF
    rw [← hfreeze_y] at this
    exact this.comp (hfreezeAna y)
  have hValueTf : AnalyticAt ℂ (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true (p + 1)
      (freeze x)) y := by
    have := hValueT
    rw [← hfreeze_y] at this
    exact this.comp (hfreezeAna y)
  rw [nbt_smallTaylorCoeff_sub hValueFf hValueTf β] at hcoef
  have hfrF := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early _
    (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y β hβ hValueF
  have hfrT := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early _
    (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true (p + 1)) y β hβ hValueT
  change smallTaylorCoeff (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p
    (freeze x)) y β = _ at hfrF
  change smallTaylorCoeff (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true (p + 1)
    (freeze x)) y β = _ at hfrT
  rw [hfrF, hfrT] at hcoef
  refine hcoef.trans (le_of_eq ?_)
  simp only [List.length_nil, zero_add]
  rw [hBnd, hr_def, div_eq_mul_inv, ← inv_pow, inv_div]
  ring

end Hilbert16.MixedLayers
