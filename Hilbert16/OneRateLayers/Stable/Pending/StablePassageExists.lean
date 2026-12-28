import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ClockSectorOpen
import Hilbert16.OneRateLayers.Pending.RealClockSectorInner
import Hilbert16.OneRateLayers.Pending.SectorMargin
import Hilbert16.OneRateLayers.Stable.PassageFields
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.Pending.DampedVolterra
import Hilbert16.OneRateLayers.Stable.Pending.DampedVolterraIntegral
import Hilbert16.OneRateLayers.Stable.Pending.StableForcingEstimates
import Hilbert16.OneRateLayers.Stable.Pending.StablePassageReal
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The stable passage continues holomorphically on a clock sector and the doubled library box, with the explicit input
room `min (stateRadius, fiberRadius) / 32`: once `Re q` exceeds `8 ‖g‖ / stateRadius`, the Volterra equation with the
damping propagator `e^{-q (s - σ)}` contracts on the half state disk, its solution is holomorphic in the clock and the
bounded arguments, solves the damped equation, and is the actual passage at real arguments.
Source: `07-regular.tex:41–45,82–90,138–146,398–429`. -/
theorem exists_stableComplexPassage_explicit : ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ {S : StableSpec} (N : StableFormalNormalization S), ∃ B : StableLibrarySize N,
      κ (stableRoomData S) * min S.stateRadius N.fiberRadius ≤ B.inputRadius ∧
        Nonempty (StableComplexPassage B) := by
  refine ⟨fun _ => 1 / 32, fun _ => by norm_num, fun {S} N => ?_⟩
  have hR := S.stateRadius_positive
  have hb := S.field.bound_positive
  have hmin : 0 < min S.stateRadius N.fiberRadius := lt_min hR N.fiber_positive
  have hpmin : 0 < min S.parameterRadius N.parameterRadius :=
    lt_min S.parameterRadius_positive N.parameter_positive
  have hbR : 0 ≤ 8 * S.field.bound / S.stateRadius := div_nonneg (by linarith) hR.le
  set T : ℝ := 8 * S.field.bound / S.stateRadius + 5 with hTdef
  have hT5 : (5 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  let B : StableLibrarySize N :=
    { threshold := T + 9
      threshold_large := by linarith
      inputRadius := min S.stateRadius N.fiberRadius / 32
      input_positive := div_pos hmin (by norm_num)
      input_room := by linarith
      parameterRadius := min S.parameterRadius N.parameterRadius / 32
      parameter_positive := div_pos hpmin (by norm_num)
      parameter_room := by linarith }
  refine ⟨B, ?_, ?_⟩
  · show 1 / 32 * min S.stateRadius N.fiberRadius ≤ min S.stateRadius N.fiberRadius / 32
    exact le_of_eq (by ring)
  -- the construction domain: the wider sector and the doubled box
  set U : Set (ℂ × StableBoundedPoint S) :=
    clockSector T 3 ×ˢ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) with hUdef
  have hUo : IsOpen U := (isOpen_clockSector hT0).prod (isOpen_stableBoundedBox_PassageFields S _ _)
  have hin2 : 2 * B.inputRadius ≤ S.stateRadius / 16 := by
    show 2 * (min S.stateRadius N.fiberRadius / 32) ≤ S.stateRadius / 16
    have := min_le_left S.stateRadius N.fiberRadius
    linarith
  have hpar2 : 2 * B.parameterRadius < S.parameterRadius := by
    show 2 * (min S.parameterRadius N.parameterRadius / 32) < S.parameterRadius
    have := min_le_left S.parameterRadius N.parameterRadius
    linarith [S.parameterRadius_positive]
  have hUpar : ∀ p ∈ U, ‖p.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    fun p hp => lt_trans hp.2.2 hpar2
  have hUin : ∀ p ∈ U, ‖p.2.1‖ < S.stateRadius / 16 := fun p hp => lt_of_lt_of_le hp.2.1 hin2
  have hUre : ∀ p ∈ U, T ≤ p.1.re := fun p hp => hp.1.1.le
  obtain ⟨hGa, hGc, hGM, hGL⟩ := stableForcing_estimates S hUpar
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the free evolution stays in a sixteenth of the state disk
  have hfree : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖Complex.exp (-(p.1 * τ)) * p.2.1‖ < S.stateRadius / 16 := by
    intro p hp τ hτ
    rw [norm_mul]
    have h1 := norm_exp_neg_mul_le_one (by linarith [hUre p hp] : 0 ≤ p.1.re) hτ.1
    have h2 := hUin p hp
    calc ‖Complex.exp (-(p.1 * τ))‖ * ‖p.2.1‖ ≤ 1 * ‖p.2.1‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < S.stateRadius / 16 := by linarith
  have hball : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1,
      Metric.closedBall (Complex.exp (-(p.1 * τ)) * p.2.1) (S.stateRadius / 4) ⊆
        Metric.ball (0 : ℂ) (S.stateRadius / 2) := by
    intro p hp τ hτ z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have h1 := hfree p hp τ hτ
    have h2 := norm_sub_norm_le z (Complex.exp (-(p.1 * τ)) * p.2.1)
    linarith
  have hMρ : S.field.bound ≤ T * (S.stateRadius / 4) := by
    have h : T * (S.stateRadius / 4) = 2 * S.field.bound + 5 * S.stateRadius / 4 := by
      rw [hTdef]
      field_simp
      ring
    rw [h]
    linarith
  have hLlam : 2 * (4 * S.field.bound / S.stateRadius) ≤ T := by
    have h : 2 * (4 * S.field.bound / S.stateRadius) = 8 * S.field.bound / S.stateRadius := by ring
    rw [h, hTdef]
    linarith
  have hy0 : AnalyticOnNhd ℂ (fun p : ℂ × StableBoundedPoint S => p.2.1) U := fun p _ =>
    ((ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.snd ℂ ℂ (StableBoundedPoint S))).analyticAt p
  have hlam : AnalyticOnNhd ℂ (fun p : ℂ × StableBoundedPoint S => p.1) U := fun p _ =>
    analyticAt_fst
  -- the damped Volterra equation on the construction domain
  obtain ⟨u, hua, huc, hue, -⟩ := exists_analytic_damped_volterra
    (P := ℂ × StableBoundedPoint S) (U := U) (Ω := Metric.ball (0 : ℂ) (S.stateRadius / 2))
    (y₀ := fun p => p.2.1) (lam := fun p => p.1) (lam₀ := T)
    (G := fun p σ v => stableForcing S σ v p.2.2) (ρ := S.stateRadius / 4)
    (M := S.field.bound) (L := 4 * S.field.bound / S.stateRadius)
    hUo Metric.isOpen_ball hy0 hlam (by linarith) hUre hGa hGc (by linarith) hball
    (div_nonneg (by linarith) hR.le) hGM hGL hMρ hLlam
  have hstates : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, ‖u p τ‖ < S.stateRadius / 2 := by
    intro p hp τ hτ
    have h1 : ‖u p τ - Complex.exp (-(p.1 * τ)) * p.2.1‖ ≤ S.stateRadius / 4 := (hue p hp τ hτ).1
    have h2 := hfree p hp τ hτ
    have h3 := norm_sub_norm_le (u p τ) (Complex.exp (-(p.1 * τ)) * p.2.1)
    linarith
  -- variation of constants: the damped integral equation
  have hint : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1,
      u p τ = p.2.1 + ∫ σ in (0 : ℝ)..τ, stableComplexField S p.1 σ (u p σ) p.2.2 := by
    intro p hp
    have hup : ContinuousOn (u p) (Icc 0 1) :=
      huc.comp (f := fun σ : ℝ => (p, σ)) (continuous_const.prodMk continuous_id).continuousOn
        (fun σ hσ => ⟨hp, hσ⟩)
    have hf : ContinuousOn (fun σ => stableForcing S σ (u p σ) p.2.2) (Icc 0 1) :=
      hGc.comp (f := fun σ : ℝ => (p, σ, u p σ))
        (continuousOn_const.prodMk (continuousOn_id.prodMk hup))
        (fun σ hσ => ⟨hp, hσ, mem_ball_zero_iff.mpr (hstates p hp σ hσ)⟩)
    exact damped_volterra_integral_form hf hup (fun τ hτ => (hue p hp τ hτ).2)
  have hinner : clockSector (T + 9) 4 ×ˢ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) ⊆ U :=
    fun p hp => ⟨clockSector_ball_subset hT5 hp.1 (Metric.mem_ball_self one_pos), hp.2⟩
  exact ⟨{
    output := fun q w => u (q, w) 1
    sectorThreshold := T + 9
    sectorSlope := 4
    sectorSlope_positive := by norm_num
    analytic := fun p hp => hua 1 h1mem p (hinner hp)
    real_identity := fun a K C hC x hx =>
      stablePassage_real_identity hT5 huc hint hstates C
        (by have h := hC.1; change T + 9 ≤ C.threshold at h; linarith) hC.2.1 hC.2.2 x hx
    real_sector := fun q hq => real_mem_clockSector_inner hT5 hq
    solution := u
    solution_continuous := huc.mono (Set.prod_mono hinner subset_rfl)
    solution_equation := fun p hp s hs => hint p (hinner hp) s hs
    solution_states := fun p hp s hs => hstates p (hinner hp) s hs
    output_eq := fun _ _ => rfl
    outerThreshold := T
    outerSlope := 3
    outerThreshold_nonneg := hT0
    outer_analytic := fun p hp => hua 1 h1mem p hp
    sector_margin := fun q hq => clockSector_ball_subset hT5 hq
    outputBound := S.stateRadius / 2
    output_bounded := fun p hp => (hstates p hp 1 h1mem).le }⟩

end Hilbert16.OneRateLayers
