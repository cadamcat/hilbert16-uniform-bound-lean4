import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffFringe
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.DefectCorrection
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.Envelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.ForwardDomains
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerCorrections1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerFullGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerGluings
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.LogLift
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.UniformDecay
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Corrections2

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

open Complex

/-- On every ready cut of the root-clipped level-`q` domain in the forward window, the area Cauchy
correction makes each glued scale of index `l ≥ q` holomorphic with a common
vanishing error, and the corrected scale of index `q` has a holomorphic
logarithm near the glued logarithm. Both errors hold at every ready point of
the clipped domain: the corrections have one global decay modulus. -/
theorem exists_inner_corrections (G : CoupledFamily A E p ell) (input_far : CoupledFarThreshold G)
    (input_zeroth : [] ∈ R.derivatives)
    (input_polylogPower : ℕ)
    (input_bufferPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower)
    (input_buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ input_bufferPower)
    (input_leading_buffer : ∀ i (r child : Fin m), r ∉ Set.range F.freeNode → r < child →
    0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child)
    (input_epsilon : Fin m → ℝ)
    (input_epsilon_positive : ∀ j, 0 < input_epsilon j)
    (input_epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = input_epsilon j)
    (input_cutoffLoss : VanishingModulus)
    (input_join_cutoff_smooth : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar →
    ContDiffAt ℝ 1 ((G.packet i sign).joinRule j hj).value z)
    (input_join_cutoff_loss : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar → input_far.threshold.Ready (A.test i).path z.re →
    ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ ((G.packet i sign).joinRule j hj).value
        z direction) ≤ input_cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) :
    ∃ (far : CoupledFarThreshold G) (scaleError logError : VanishingModulus) (cutFloor : ℝ),
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ (q : Fin m) (hq : q ≤ p),
          (∀ l, q ≤ l →
            AnalyticOnNhd ℂ (innerProxyScale G i l q hq ub)
              (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩
                {z : ℂ | ub < z.re}) ∧
            ∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q,
              far.threshold.Ready (A.test i).path z.re →
              ‖innerProxyScale G i l q hq ub z - innerFullScale G i l q hq z‖ ≤
                scaleError.value z.re) ∧
          AnalyticOnNhd ℂ (innerProxyLog G i q hq ub)
            (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩
              {z : ℂ | ub < z.re}) ∧
          (∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩
              {z : ℂ | ub < z.re},
            Complex.exp (innerProxyLog G i q hq ub z) = innerProxyScale G i q q hq ub z) ∧
          ∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q,
            far.threshold.Ready (A.test i).path z.re →
            ‖innerProxyLog G i q hq ub z - innerFullLog G i q q hq z‖ ≤ logError.value z.re := by
  obtain ⟨defectFar, M, hM, hdefectBase, hdefect⟩ := (exists_inner_defect_decay G (input_far := input_far) (input_zeroth := input_zeroth) (input_polylogPower := input_polylogPower) (input_bufferPower := input_bufferPower) (input_polylog_bound := input_polylog_bound) (input_buffer_bound := input_buffer_bound) (input_leading_buffer := input_leading_buffer) (input_epsilon := input_epsilon) (input_epsilon_positive := input_epsilon_positive) (input_epsilon_fixed := input_epsilon_fixed) (input_cutoffLoss := input_cutoffLoss) (input_join_cutoff_smooth := input_join_cutoff_smooth) (input_join_cutoff_loss := input_join_cutoff_loss))
  obtain ⟨ratioFar, D, hD, _, hratio⟩ := (exists_inner_ratio_decay G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_polylog_bound := input_polylog_bound) (input_cutoffLoss := input_cutoffLoss))
  obtain ⟨control, hcontrolBase, hcontrol⟩ := exists_coupled_threshold_error_and_height
    (combineCoupledFarThreshold defectFar ratioFar) zero_lt_one
  obtain ⟨C₀, _, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  obtain ⟨δ, hδ, hδlim, hcommon⟩ :=
    exists_areaCauchyTransform_common_decay_modulus (-1) 1 0 M (by norm_num) hM.le
  let ρ : ℝ → ℝ := fun u => D * Real.exp (-u) + δ u
  have hρ : ∀ u, 0 ≤ ρ u := fun u => add_nonneg (mul_nonneg hD.le (Real.exp_pos _).le) (hδ u)
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, mul_zero, zero_add] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D).add hδlim
  obtain ⟨smallStart, hsmallStart⟩ := eventually_atTop.mp
    (hρlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  obtain ⟨far, hfarBase, hfloor⟩ := exists_coupled_threshold_real_floor control smallStart
  let logError : VanishingModulus := ⟨fun u => 2 * ρ u,
    fun u => mul_nonneg (by norm_num) (hρ u), by simpa only [mul_zero] using hρlim.const_mul 2⟩
  refine ⟨far, ⟨δ, hδ, hδlim⟩, logError, 0, fun i u h => hdefectBase i u
    (combineCoupledFarThreshold_ready (hcontrolBase i u (hfarBase i u h))).1, ?_⟩
  intro i ub hub hanchor hcutReady q hq
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩ {z : ℂ | ub < z.re}
  have hU : IsOpen U := (innerFullGlue_local G i q hq q).2.2.1.inter
    (isOpen_lt continuous_const Complex.continuous_re)
  have hpath {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q) :
      ∃ sign j, z ∈ ((A.test i).geometry.room sign j).domain := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign hsign
    exact ⟨sign, j, hband⟩
  have hparts {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q)
      (hready : far.threshold.Ready (A.test i).path z.re) :
      defectFar.threshold.Ready (A.test i).path z.re ∧
        ratioFar.threshold.Ready (A.test i).path z.re ∧
        (A.test i).geometry.error.value z.re ≤ 1 ∧ ρ z.re < 1 / 2 ∧
        (∀ sign j, z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) := by
    obtain ⟨sign, j, hband⟩ := hpath hz
    have hstart := path_start_lt_of_band_mem (A.test i).geometry hband
    obtain ⟨hdefectReady, hratioReady⟩ :=
      combineCoupledFarThreshold_ready (hcontrolBase i z.re (hfarBase i z.re hready))
    obtain ⟨herror, hheight⟩ := hcontrol i z.re (hfarBase i z.re hready) ((A.test i).geometry.commonStart_lt_of_mem_room hband)
    exact ⟨hdefectReady, hratioReady, herror,
      hsmallStart z.re (hfloor i z.re hstart.le hready).le,
      fun sign' j' h => hheight sign' j' z rfl h⟩
  have hstrip : ∀ z ∈ U, ub < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
    intro z hz
    obtain ⟨sign, j, hband⟩ := hpath hz.1
    exact ⟨hz.2, abs_le.mp ((hparts hz.1 (hcutReady z.re hz.2.le)).2.2.2.2 sign j hband)⟩
  have hstrip0 : ∀ z ∈ U, (0 : ℝ) < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 :=
    fun z hz => ⟨hub.trans_lt (hstrip z hz).1, (hstrip z hz).2⟩
  have hscale (l : Fin m) (hql : q ≤ l) :
      DifferentiableOn ℂ (innerProxyScale G i l q hq ub) U ∧
        ∀ z, ‖innerProxyScale G i l q hq ub z - innerFullScale G i l q hq z‖ ≤ δ z.re := by
    have hbound : ∀ z ∈ U, ‖pathDefect (innerFullScale G i l q hq) z‖ ≤ M * Real.exp (-z.re) :=
      fun z hz => (hdefect i l q hq z hql hz.1 (hanchor.trans hz.2.le)
        (hparts hz.1 (hcutReady z.re hz.2.le)).1).1
    obtain ⟨hint, hhol, _, _, _⟩ := hcorrection U (innerFullScale G i l q hq) (-1) 1 ub M hU
      ((innerFullGlue_local G i q hq l).2.2.2.1.mono inter_subset_left) (by norm_num) hM.le
      hstrip hbound
    refine ⟨hhol, fun z => ?_⟩
    have hdifference : innerProxyScale G i l q hq ub z - innerFullScale G i l q hq z =
        -((Complex.I / 2) * areaCauchyTransform
          (zeroExtendedPathDefect U (innerFullScale G i l q hq)) z) := by
      simp only [innerProxyScale, innerScaleCorrection, U]
      ring
    rw [hdifference, norm_neg, norm_mul]
    calc
      _ ≤ ‖areaCauchyTransform (zeroExtendedPathDefect U (innerFullScale G i l q hq)) z‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by norm_num [norm_div])
      _ ≤ δ z.re := hcommon _ hint.aestronglyMeasurable
        (Eventually.of_forall (norm_zeroExtendedPathDefect_le hM.le hstrip0 hbound)) z
  obtain ⟨hscaleHol, hscaleErr⟩ := hscale q le_rfl
  have hrelative {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q)
      (hready : far.threshold.Ready (A.test i).path z.re) :
      ‖innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1‖ ≤
        ρ z.re := by
    obtain ⟨_, hratioReady, herror, _, _⟩ := hparts hz hready
    obtain ⟨sign, j, hband⟩ := hpath hz
    have hreference := (A.test i).geometry.reference_positive sign j q z.re hband.1
    have hden : 1 ≤ ‖Complex.exp (innerFullLog G i q q hq z)‖ := by
      rw [Complex.norm_exp]
      calc
        1 = Real.exp 0 := by simp
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [innerFullLog_re_lower G hq le_rfl hz])
    have heq : innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1 =
        (innerFullScale G i q q hq z / Complex.exp (innerFullLog G i q q hq z) - 1) +
          (innerProxyScale G i q q hq ub z - innerFullScale G i q q hq z) /
            Complex.exp (innerFullLog G i q q hq z) := by ring
    rw [heq]
    calc
      _ ≤ ‖innerFullScale G i q q hq z / Complex.exp (innerFullLog G i q q hq z) - 1‖ +
          ‖(innerProxyScale G i q q hq ub z - innerFullScale G i q q hq z) /
            Complex.exp (innerFullLog G i q q hq z)‖ := norm_add_le _ _
      _ ≤ D * Real.exp (-z.re) + δ z.re := add_le_add (hratio i q hq z hz hratioReady)
        (by rw [norm_div]; exact (div_le_self (norm_nonneg _) hden).trans (hscaleErr z))
  have hsmall {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q)
      (hready : far.threshold.Ready (A.test i).path z.re) :
      ‖innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1‖ ≤
        (1 : ℝ) / 2 :=
    (hrelative hz hready).trans (hparts hz hready).2.2.2.1.le
  obtain ⟨_, hlog, hidentity, _⟩ := perturbedLogarithm_properties hU
    (((innerFullGlue_local G i q hq q).2.2.2.2.continuousOn).mono inter_subset_left) hscaleHol
    (fun z hz => hsmall hz.1 (hcutReady z.re hz.2.le))
  refine ⟨fun l hql => ⟨(hscale l hql).1.analyticOnNhd hU,
    fun z _ _ => (hscale l hql).2 z⟩, hlog, hidentity, ?_⟩
  intro z hz hready
  have hlift : ‖innerProxyLog G i q hq ub z - innerFullLog G i q q hq z‖ ≤
      2 * ‖innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1‖ := by
    simpa only [innerProxyLog, perturbedLogarithm, add_sub_cancel_left] using
      norm_log_le_two_mul_norm_sub_one (hsmall hz hready)
  exact hlift.trans (mul_le_mul_of_nonneg_left (hrelative hz hready) (by norm_num))

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
