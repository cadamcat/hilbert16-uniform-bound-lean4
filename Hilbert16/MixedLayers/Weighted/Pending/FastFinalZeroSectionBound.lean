import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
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
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLowerBall
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Joint zero-section bounds for the fast-damping presentation -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A point of the closed slot polydisc of radius `κ.slot` and the closed ordinary ball of radius
`κ.radius` about the complexified germ lies in the stage-`true` wide room. -/
private theorem fastFinal_zeroSection_mem_wide {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ)
    (y : (Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℂ) ×
      ComplexSpace n)
    (hslot : ∀ t, ‖y.1 t‖ ≤ κ.slot)
    (hord : y.2 ∈ Metric.closedBall (fun j => (b j : ℂ)) κ.radius) :
    y ∈ fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
      κ.parameter ν true p := by
  have hopen : y.2 ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hord
  have hdom : y.2 ∈ (fastChartData A).ordinaryDomain :=
    κ.ball_inside (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hopen)
  have hcov := κ.ball_cover y.2 hopen
  have hwide : y.2 ∈ Metric.closedBall (fun j => (b j : ℂ)) (3 / 2 * κ.radius) := by
    have hle : κ.radius ≤ 3 / 2 * κ.radius := by
      simpa [one_mul] using
        mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 3 / 2) κ.radius_pos.le
    exact Metric.closedBall_subset_closedBall hle hord
  have hunitLower := fastRatioUnit_lower_ball g Φ κ y.2 hwide
  have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ := by
    linarith [κ.cutoff_small, κ.cutoff_pos, hunitLower]
  have hunitNe : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hfloor
    linarith [κ.cutoff_pos]
  have hnum :=
    (fastPoleRatio_corrections_small g Φ κ (fastExtension D) y.1
      (fun t => (hslot t).trans (by linarith [κ.slot_pos])) y.2).1
  have hfactor :
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t ≠ 0 := by
    intro hzero
    have hsum :
        ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t = -1 := by
      linear_combination hzero
    have : (1 : ℝ) ≤ 1 / 4 := by simpa [hsum, norm_neg, norm_one] using hnum
    norm_num at this
  change y.2 ∈ (fastChartData A).ordinaryDomain ∧
    ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ < 2 * κ.amplitude ∧
    ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < 2 * κ.state ∧
    ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ <
      2 * κ.parameter ∧
    (∀ t, ‖y.1 t‖ < 2 * κ.slot) ∧
    g.ratioUnit (fastExtension D) y.2 *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) ≠ 0 ∧
    (true = false → _) ∧
    2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖
  exact ⟨hdom,
    lt_trans hcov.1 (by linarith [κ.amplitude_pos]),
    lt_trans hcov.2.1 (by linarith [κ.state_pos]),
    lt_trans hcov.2.2 (by linarith [κ.parameter_pos]),
    fun t => lt_of_le_of_lt (hslot t) (by linarith [κ.slot_pos]),
    mul_ne_zero hunitNe hfactor, (by intro h; cases h), hfloor⟩

/-- A fixed charge and bin have a uniform bounded analytic neighbourhood of the zero section over
the whole ordinary box, in the small arguments and ordinary inputs together.
Source: `08-mixed.tex:1230–1252,1375–1400`. -/
theorem fastPreChart_final_zero_section_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ ν (hν : 0 ≤ ν) (p : ℤ), ∃ ρ M : ℝ, 0 < ρ ∧
      ∀ w ∈ κ.box,
        ∀ y : (Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℂ) ×
          ComplexSpace n,
        (∀ t, ‖y.1 t‖ ≤ ρ) → ‖y.2 - w‖ ≤ ρ →
          y ∈ fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
              κ.parameter ν true p ∧
            ‖fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p y‖ ≤ M := by
  intro ν hν p
  let germ : ComplexSpace n := fun j => (b j : ℂ)
  let slotBall : Set (Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℂ) :=
    Metric.closedBall 0 κ.slot
  let ordBall : Set (ComplexSpace n) := Metric.closedBall germ κ.radius
  let Kset : Set
      ((Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℂ) ×
        ComplexSpace n) :=
    slotBall ×ˢ ordBall
  have hK : IsCompact Kset :=
    (isCompact_closedBall
        (0 : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℂ)
        κ.slot).prod
      (isCompact_closedBall germ κ.radius)
  have hKwide : Kset ⊆ fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
      κ.state κ.parameter ν true p := by
    intro y hy
    rcases Set.mem_prod.mp hy with ⟨hys, hyo⟩
    have hslotNorm : ‖y.1‖ ≤ κ.slot := by
      rw [Metric.mem_closedBall, dist_zero_right] at hys
      exact hys
    have hslot : ∀ t, ‖y.1 t‖ ≤ κ.slot :=
      (pi_norm_le_iff_of_nonneg κ.slot_pos.le).1 hslotNorm
    exact fastFinal_zeroSection_mem_wide g Φ κ ν hν p y hslot hyo
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((fastValue_analytic_wide g Φ κ word ν true p).continuousOn.mono hKwide)
  set ρ : ℝ := min κ.slot (κ.radius / 4)
  have hρpos : 0 < ρ :=
    lt_min κ.slot_pos (div_pos κ.radius_pos (by norm_num : (0 : ℝ) < 4))
  have hρslot : ρ ≤ κ.slot := min_le_left _ _
  have hρrad : ρ ≤ κ.radius / 4 := min_le_right _ _
  refine ⟨ρ, M, hρpos, ?_⟩
  intro w hw y hySlot hyNear
  have hslot : ∀ t, ‖y.1 t‖ ≤ κ.slot := fun t => (hySlot t).trans hρslot
  have hyslot : y.1 ∈ slotBall := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg κ.slot_pos.le).2 hslot
  have htri : ‖y.2 - germ‖ ≤ ‖y.2 - w‖ + ‖w - germ‖ := by
    have : y.2 - germ = (y.2 - w) + (w - germ) := by
      ext j
      simp
    rw [this]
    exact norm_add_le _ _
  have hwg : ‖w - germ‖ < κ.radius / 2 := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp (κ.box_inner hw)
  have hsum : κ.radius / 4 + κ.radius / 2 = (3 / 4) * κ.radius := by ring
  have h34 : (3 / 4) * κ.radius ≤ κ.radius := by
    simpa [one_mul] using
      mul_le_mul_of_nonneg_right (by norm_num : (3 / 4 : ℝ) ≤ 1) κ.radius_pos.le
  have hnear : ‖y.2 - w‖ + ‖w - germ‖ < ρ + κ.radius / 2 := by
    linarith [hyNear, hwg]
  have hρsum : ρ + κ.radius / 2 ≤ (3 / 4) * κ.radius := by
    linarith [hρrad, hsum]
  have hlt : ‖y.2 - germ‖ < κ.radius :=
    (htri.trans_lt hnear).trans_le (hρsum.trans h34)
  have hyord : y.2 ∈ ordBall := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_lt hlt
  have hyK : y ∈ Kset := Set.mem_prod.mpr ⟨hyslot, hyord⟩
  exact ⟨hKwide hyK, hM y hyK⟩

end Hilbert16.MixedLayers
