import Hilbert16.Blueprint.ComplexCorrection.HolomorphicCauchyCorrection
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalCauchyWindows.ClosedValue
import Hilbert16.PackageProofs.TerminalCauchyWindows.Components
import Hilbert16.PackageProofs.TerminalCauchyWindows.CoordinateData
import Hilbert16.PackageProofs.TerminalCauchyWindows.DomainRegularity
import Hilbert16.PackageProofs.TerminalCauchyWindows.EndDistances
import Hilbert16.PackageProofs.TerminalCauchyWindows.GlobalAngles
import Hilbert16.PackageProofs.TerminalCauchyWindows.LateralAngles
import Hilbert16.PackageProofs.TerminalCauchyWindows.SourceEnvelope
import Hilbert16.PackageProofs.TerminalCauchyWindows.StripCorrection
import Hilbert16.PackageProofs.TerminalCauchyWindows.UniformSourceControl
import Hilbert16.PackageProofs.TerminalCauchyWindows.WindowGeometry
import Hilbert16.PackageProofs.TerminalWindowLimits.Components
import Hilbert16.PackageProofs.TerminalWindowLimits.FlatWindow
import Hilbert16.PackageProofs.TerminalWindowLimits.FrontierBounds
import Hilbert16.PackageProofs.TerminalWindowLimits.LateralData
import Hilbert16.PackageProofs.TerminalWindowLimits.RealWindow
import Hilbert16.PackageProofs.TerminalWindowLimits.WindowBarrier
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Envelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDefects
/-!
# Terminal comparison on finite windows

The actual normalized values retain their finite supported defects. Uniform
costs give small unweighted Cauchy corrections after a receding left column.
The two lateral boundary limits then identify the ordinary coefficients;
their common value controls the whole inner wedge, including its sides.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter MeasureTheory
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- The selected terminal domain ends at the middle of the last collar,
where the ordinary coefficient is compared with the normalized value. -/
def terminalInnerSide {G : SelectedCoupledPrefix V p ell}
    {earlier : EarlierTerminalZero G a} (I : TerminalIsolation G a last earlier)
    (sign : Bool) : Set ℂ :=
  terminalCoupledDomain I.narrowing.geometry sign p ∩
    {z | signedHeight sign z < (I.narrowing.geometry.room sign p).good z.re}

/-- Common quantitative data for one fixed finite terminal calculation.
There is no common time of return to deeper ordinary boxes. Both fixed-path
tail windows and families of different anchored paths are permitted.
Source: 03-separation.tex:1128–1147,1335–1374,1410–1427. -/
structure ControlledTerminalFamily (V : PacketPathSupply C D)
    (p : Fin m) (ell : Space m) (a : ℝ) (last : p.val + 1 = m) where
  selected : ℕ → SelectedCoupledPrefix V p ell
  earlier : ∀ q, EarlierTerminalZero (selected q) a
  isolated : ∀ q, TerminalIsolation (selected q) a last (earlier q)
  anchor : ℕ → ℝ
  anchors_far : Tendsto anchor atTop atTop
  left : ℕ → ℝ
  left_after : ∀ q, (isolated q).left < left q
  backstep : ℝ
  backstep_positive : 0 < backstep
  left_backstep : ∀ q, anchor q - backstep ≤ left q
  window_room : ∀ q, left q + 2 ≤ anchor q
  bound : ℝ
  bound_positive : 0 < bound
  constant_bound : ∀ q, (isolated q).constant ≤ bound
  precision : ℝ
  precision_positive : 0 < precision
  precision_bound : ∀ q, precision ≤ (isolated q).precision
  sourceCount : ℕ
  source_count : ∀ q sign, ((isolated q).next.coupled.packet () sign).sourceCount ≤ sourceCount
  costExponent : ℝ
  costExponent_positive : 0 < costExponent
  cost_growth : ∀ q sign j z, z ∈ terminalInnerSide (isolated q) sign →
    left q < z.re → ((isolated q).source sign j).value z ≠ 0 →
      Real.exp (costExponent * Real.exp z.re) ≤ ((isolated q).source sign j).cost z
  stripHeight : ℝ
  stripHeight_positive : 0 < stripHeight
  strip : ∀ q sign z, z ∈ terminalInnerSide (isolated q) sign →
    left q < z.re → |z.im| ≤ stripHeight
  geometry_bound : ∀ q, (isolated q).narrowing.geometry.constant ≤ bound
  polylogPower : ℕ
  polylog_bound : ∀ q, (isolated q).narrowing.geometry.polylogPower ≤ polylogPower
  bufferPower : ℕ
  buffer_bound : ∀ q, (isolated q).narrowing.geometry.bufferPower ≤ bufferPower
  side_weight_bound : ∀ q, (isolated q).narrowing.geometry.sideWeight ≤ bound
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  epsilon_fixed : ∀ q j, (isolated q).narrowing.geometry.epsilon j = epsilon j
  geometryError : VanishingModulus
  geometry_error : ∀ q u, (isolated q).narrowing.geometry.commonStart < u →
    (isolated q).narrowing.geometry.error.value u ≤ geometryError.value u
  ordinaryCompact : Set (ComplexSpace n)
  ordinary_compact : IsCompact ordinaryCompact
  coefficient_room : ∀ sign, ordinaryCompact ⊆
    (C.coefficient sign (Function.update ell p a)).domain
  ordinary_range : ∀ q sign z, z ∈ closure (terminalInnerSide (isolated q) sign) →
    left q < z.re → (isolated q).next.test.ordinary.value z ∈ ordinaryCompact

namespace ControlledTerminalFamily

variable (A : ControlledTerminalFamily V p ell a last)

def domain (q : ℕ) : Set ℂ :=
  {z | (∃ sign, z ∈ terminalInnerSide (A.isolated q) sign) ∧ A.left q < z.re}

def window (q : ℕ) : Set ℂ := A.domain q ∩ {z | |z.re - A.anchor q| < 1}

def value (q : ℕ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ terminalCoupledDomain (A.isolated q).narrowing.geometry true p then
    (A.isolated q).value true z
  else (A.isolated q).value false z

def coordinate (q : ℕ) (z : ℂ) : ℂ :=
  (A.isolated q).next.test.path.freeLog z (A.isolated q).lastFree

def source (q : ℕ) : ℂ → ℂ :=
  (A.domain q).indicator (fun z =>
    fderiv ℝ (A.value q) z Complex.I - Complex.I * fderiv ℝ (A.value q) z 1)

def corrected (q : ℕ) (z : ℂ) : ℂ :=
  A.value q z - (Complex.I / 2) * Separation.areaCauchyTransform (A.source q) z

def coefficient (A : ControlledTerminalFamily V p ell a last) (sign : Bool) (t : Space n) : ℂ :=
  (C.coefficient sign (Function.update ell p a)).value (fun j => (t j : ℂ))

end ControlledTerminalFamily

/-- Actual unweighted corrections and the geometry of the last logarithm.
No injectivity of that logarithmic coordinate is assumed. The frontier of a
finite window consists only of its two ends and the actual terminal collars.
Source: 03-separation.tex:1128–1209,1410–1427. -/
structure TerminalCauchyWindows (A : ControlledTerminalFamily V p ell a last) where
  domain_open : ∀ q, IsOpen (A.domain q)
  ray_covered : ∀ q (u : ℝ), A.left q < u → (u : ℂ) ∈ A.domain q
  smooth : ∀ q, ContDiffOn ℝ 1 (A.value q) (A.domain q)
  source_integrable : ∀ q, Integrable (A.source q)
  sourceBound : ℝ
  sourceBound_positive : 0 < sourceBound
  source_bound : ∀ q, ∀ᵐ z, ‖A.source q z‖ ≤ sourceBound
  envelopeAmplitude : ℝ
  envelopeAmplitude_positive : 0 < envelopeAmplitude
  envelope : ∀ q, ∀ᵐ z, ‖A.source q z‖ ≤
    envelopeAmplitude * Separation.stripSourceEnvelope
      (-A.stripHeight) A.stripHeight (A.left q) z
  corrected_holomorphic : ∀ q, DifferentiableOn ℂ (A.corrected q) (A.domain q)
  corrected_continuous : ∀ q, ContinuousOn (A.corrected q) (closure (A.domain q))
  correctionConstant : ℝ
  correctionConstant_positive : 0 < correctionConstant
  correction_bound : ∀ q z, ‖A.corrected q z - A.value q z‖ ≤
    correctionConstant * Real.exp (-A.left q)
  correction_tail : ∀ q, Tendsto (fun z => A.corrected q z - A.value q z)
    (comap Complex.re atTop) (𝓝 0)
  correctedBound : ℝ
  correctedBound_positive : 0 < correctedBound
  corrected_bound : ∀ q z, z ∈ closure (A.domain q) → ‖A.corrected q z‖ ≤ correctedBound
  coordinate_holomorphic : ∀ q, AnalyticOnNhd ℂ (A.coordinate q) (closure (A.window q))
  coordinate_real : ∀ q (u : ℝ), A.left q < u → (A.coordinate q u).im = 0
  window_frontier : ∀ᶠ q in atTop, ∀ z ∈ frontier (A.window q),
    |z.re - A.anchor q| = 1 ∨ ∃ sign,
      z = atHeight sign z.re (((A.isolated q).narrowing.geometry.room sign p).good z.re)
  lateral_covered : ∀ᶠ q in atTop, ∀ sign u, |u - A.anchor q| ≤ 1 →
    atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u) ∈
      closure (A.window q)
  angle_bound : ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop,
    ∀ z ∈ closure (A.window q), |(A.coordinate q z).im| ≤ Real.pi / 2 + δ
  lateral_angles : ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop, ∀ sign u,
    |u - A.anchor q| ≤ 1 →
    |(A.coordinate q
      (atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u))).im -
        lateralSign sign * (Real.pi / 2)| ≤ δ
  endDistance : ℕ → ℝ
  ends_escape : Tendsto endDistance atTop atTop
  left_end : ∀ᶠ q in atTop, ∀ z ∈ closure (A.window q), z.re = A.anchor q - 1 →
    ∀ w ∈ closure (A.window q), w.re = A.anchor q →
      endDistance q ≤ (A.coordinate q w).re - (A.coordinate q z).re
  right_end : ∀ᶠ q in atTop, ∀ z ∈ closure (A.window q), z.re = A.anchor q + 1 →
    ∀ w ∈ closure (A.window q), w.re = A.anchor q →
      endDistance q ≤ (A.coordinate q z).re - (A.coordinate q w).re

/-- Slow variation is local to each fixed target window. Every individual
ordinary path still returns to the original germ point at infinity.
Source: 03-separation.tex:1148–1166,1410–1427. -/
structure TerminalOrdinaryWindow (A : ControlledTerminalFamily V p ell a last)
    (t : Space n) : Prop where
  target_room : (fun j => (t j : ℂ)) ∈ A.ordinaryCompact
  slow_window : ∀ r ε : ℝ, 0 < r → 0 < ε → ∀ᶠ q in atTop,
    ∀ z ∈ closure (A.domain q), |z.re - A.anchor q| ≤ r →
      ‖(A.isolated q).next.test.ordinary.value z - (fun j => (t j : ℂ))‖ < ε

/-- Both lateral germs give the real limit. Once they have been identified,
the same limit holds throughout the inner wedge and every already used band,
even for targets approaching one of its sides. -/
structure TerminalWindowLimits (A : ControlledTerminalFamily V p ell a last)
    (t : Space n) : Prop where
  real_limits : ∀ sign, Tendsto (fun q => A.value q (A.anchor q))
    atTop (𝓝 (A.coefficient sign t))
  inner_limit : ∀ z : ℕ → ℂ, (∀ q, z q ∈ A.domain q) →
    (∀ q, (z q).re = A.anchor q) →
      Tendsto (fun q => A.value q (z q)) atTop (𝓝 (A.coefficient true t))

namespace Packages

/-- Use the finite normalized source costs to obtain a common integrable
strip envelope, correct the actual glued value by I/2 times its area Cauchy
transform, and locate the two terminal boundaries in the actual last free
logarithm. Both end distances diverge without an injective coordinate map.
Source: 03-separation.tex:1128–1147,1168–1197,1335–1374,1410–1427. -/
theorem separation_terminal_cauchy_windows
    (A : ControlledTerminalFamily V p ell a last) : Nonempty (TerminalCauchyWindows A) := by
  classical
  have hregular : (∀ q, IsOpen (A.domain q)) ∧
      (∀ q (u : ℝ), A.left q < u → (u : ℂ) ∈ A.domain q) ∧
      (∀ q, ContDiffOn ℝ 1 (A.value q) (A.domain q)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q
      exact Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_inner_domain_isOpen (A.isolated q) (A.left q)
    · intro q u hu
      exact Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_inner_domain_ray (A.isolated q) (A.left_after q) hu
    · intro q
      exact Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_inner_value_smooth (A.isolated q) (A.left q)
  obtain ⟨M, hM, hdefect⟩ := Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_defect_envelope
    A.selected A.earlier A.isolated
    (fun q sign => terminalInnerSide (A.isolated q) sign)
    (fun _ _ _ hz => hz.1) A.left A.left_after
    A.bound A.precision A.costExponent
    A.bound_positive A.precision_positive A.costExponent_positive
    A.constant_bound A.precision_bound A.sourceCount A.source_count A.cost_growth
  have henv : ∀ q z, ‖A.source q z‖ ≤ M *
      Separation.stripSourceEnvelope (-A.stripHeight) A.stripHeight (A.left q) z := by
    intro q z
    by_cases hz : z ∈ A.domain q
    · obtain ⟨sign, hside⟩ := hz.1
      have hstrip := abs_le.mp (A.strip q sign z hside hz.2)
      have hleft : z.re ∈ Set.Ioi (A.left q) := hz.2
      have him : z.im ∈ Set.Icc (-A.stripHeight) A.stripHeight := hstrip
      have hb := hdefect q z hz.1 hz.2
      have hvalue : A.value q = Separation.lateralGlue
          (fun sign => terminalCoupledDomain (A.isolated q).narrowing.geometry sign p)
          (A.isolated q).value := rfl
      rw [← hvalue] at hb
      simpa only [ControlledTerminalFamily.source, Set.indicator_of_mem hz,
        Separation.pathDefect, Separation.stripSourceEnvelope,
        Set.indicator_of_mem hleft, Set.indicator_of_mem him, mul_one]
        using hb
    · simp only [ControlledTerminalFamily.source, Set.indicator_of_notMem hz, norm_zero]
      exact mul_nonneg hM.le (Separation.stripSourceEnvelope_nonneg _ _ _ _)
  obtain ⟨L, hL⟩ := Hilbert16.PackageProofs.TerminalCauchyWindows.lower_bound_of_backstep A.anchor A.left A.backstep
    A.anchors_far A.left_backstep
  have hmeas : ∀ q, AEStronglyMeasurable (A.source q) volume := by
    intro q
    change AEStronglyMeasurable
      ((A.domain q).indicator (Separation.pathDefect (A.value q))) volume
    exact Hilbert16.PackageProofs.TerminalCauchyWindows.aestronglyMeasurable_defect_source (hregular.1 q) (hregular.2.2 q)
  obtain ⟨B, K, hB, hK, hcontrol⟩ := Hilbert16.PackageProofs.TerminalCauchyWindows.uniform_strip_source_control A.source A.left
    (-A.stripHeight) A.stripHeight M L (by linarith [A.stripHeight_positive]) hM hL hmeas
    (fun q => Eventually.of_forall (henv q))
  have hsub (q : ℕ) : (fun z => A.corrected q z - A.value q z) =
      (fun z => -((Complex.I / 2) * Separation.areaCauchyTransform (A.source q) z)) := by
    funext z
    simp only [ControlledTerminalFamily.corrected]
    ring
  have hcorrection : ∀ q z, ‖A.corrected q z - A.value q z‖ ≤
      K * Real.exp (-A.left q) := by
    intro q z
    change ‖(fun z => A.corrected q z - A.value q z) z‖ ≤ _
    rw [hsub q, norm_neg]
    exact (hcontrol q).2.2.2.1 z
  have hcommon : ∀ q z, ‖A.corrected q z - A.value q z‖ ≤ K * Real.exp (-L) := by
    intro q z
    exact (hcorrection q z).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (hL q))) hK.le)
  have hclosed (q : ℕ) := Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_inner_value_closure (A.isolated q) (A.left_after q)
  have hcomparison : ∀ q z, z ∈ closure (A.window q) →
      |(A.coordinate q z).re - Real.exp z.re| ≤ A.geometryError.value z.re := by
    intro q z hz
    have hinner : z ∈ closure (Hilbert16.PackageProofs.TerminalCauchyWindows.terminalInnerDomain (A.isolated q) (A.left q)) :=
      closure_mono inter_subset_left hz
    exact (Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_coordinate_re_sub_exp_le (A.isolated q) (A.left_after q) hinner).trans
      (A.geometry_error q z.re (by
          obtain ⟨sign, j, _, hroom, _⟩ :=
            Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_coordinate_eq_logarithm
              (A.isolated q) (A.left_after q) hinner
          rw [← (A.isolated q).narrowing.geometry.common_start sign j]
          exact hroom.1))
  obtain ⟨endDistance, hescape, hleft, hright⟩ :=
    Hilbert16.PackageProofs.TerminalCauchyWindows.coordinate_end_distances A.coordinate A.window A.anchor A.geometryError A.anchors_far
      hcomparison
  refine ⟨{
    domain_open := hregular.1
    ray_covered := hregular.2.1
    smooth := hregular.2.2
    source_integrable := fun q => (hcontrol q).1
    sourceBound := B
    sourceBound_positive := hB
    source_bound := fun q => (hcontrol q).2.1
    envelopeAmplitude := M
    envelopeAmplitude_positive := hM
    envelope := fun q => Eventually.of_forall (henv q)
    corrected_holomorphic := ?_
    corrected_continuous := ?_
    correctionConstant := K
    correctionConstant_positive := hK
    correction_bound := hcorrection
    correction_tail := ?_
    correctedBound := A.bound + K * Real.exp (-L)
    correctedBound_positive := add_pos A.bound_positive (mul_pos hK (Real.exp_pos _))
    corrected_bound := ?_
    coordinate_holomorphic := fun q =>
      (hclosed q).2.2.mono (closure_mono inter_subset_left)
    coordinate_real := fun q u hu => Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_coordinate_real (A.isolated q) (A.left_after q) hu
    window_frontier := Eventually.of_forall (fun q =>
      (Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_window_geometry (A.isolated q) (A.left_after q) (A.window_room q)).1)
    lateral_covered := Eventually.of_forall (fun q =>
      (Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_window_geometry (A.isolated q) (A.left_after q) (A.window_room q)).2)
    angle_bound := ?_
    lateral_angles := ?_
    endDistance := endDistance
    ends_escape := hescape
    left_end := hleft
    right_end := hright }⟩
  · intro q
    apply holomorphic_cauchy_correction (A.domain q) (hregular.1 q)
      (A.value q) (A.source q) (hregular.2.2 q) (hcontrol q).1 B hB.le (hcontrol q).2.1
    intro z hz
    simp only [ControlledTerminalFamily.source, Set.indicator_of_mem hz]
  · intro q
    have heq : A.corrected q = fun z => A.value q z + (A.corrected q z - A.value q z) := by
      funext z
      ring
    rw [heq]
    refine (hclosed q).1.add ?_
    have hcont : Continuous (fun z => A.corrected q z - A.value q z) := by
      rw [hsub q]
      exact (hcontrol q).2.2.1.neg
    exact hcont.continuousOn
  · intro q
    rw [hsub q]
    simpa only [neg_zero] using (hcontrol q).2.2.2.2.neg
  · intro q z hz
    calc
      ‖A.corrected q z‖ = ‖A.value q z + (A.corrected q z - A.value q z)‖ := by
        congr 1
        ring
      _ ≤ ‖A.value q z‖ + ‖A.corrected q z - A.value q z‖ := norm_add_le _ _
      _ ≤ A.bound + K * Real.exp (-L) :=
        add_le_add (((hclosed q).2.1 z hz).trans (A.constant_bound q)) (hcommon q z)
  · intro δ hδ
    obtain ⟨e, he, hehalf, hratio⟩ := Hilbert16.PackageProofs.TerminalCauchyWindows.angle_slack_ratio δ hδ
    filter_upwards [Hilbert16.PackageProofs.TerminalCauchyWindows.error_small_on_windows A.anchor A.geometryError A.anchors_far he]
      with q hq z hz
    have hinner : z ∈ closure (Hilbert16.PackageProofs.TerminalCauchyWindows.terminalInnerDomain (A.isolated q) (A.left q)) :=
      closure_mono inter_subset_left hz
    have herr : (A.isolated q).narrowing.geometry.error.value z.re ≤ e :=
      (A.geometry_error q z.re (by
          obtain ⟨sign, j, _, hroom, _⟩ :=
            Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_coordinate_eq_logarithm
              (A.isolated q) (A.left_after q) hinner
          rw [← (A.isolated q).narrowing.geometry.common_start sign j]
          exact hroom.1)).trans (hq z.re (Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_window_re_bound _ _ hz))
    exact (Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_inner_angle_bound (A.isolated q) (A.left_after q) hehalf hinner herr).trans
      hratio
  · intro δ hδ
    let δ₀ := min δ (Real.pi / 4)
    have hδ0 : 0 < δ₀ := lt_min hδ (by linarith [Real.pi_pos])
    have hδ0lt : δ₀ < Real.pi / 2 :=
      (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hδ0le : δ₀ ≤ δ := min_le_left _ _
    have hfar : ∀ᶠ q in atTop,
        Real.log (A.epsilon p / Real.sin δ₀) + 1 ≤ A.anchor q :=
      A.anchors_far.eventually (eventually_ge_atTop _)
    filter_upwards [hfar] with q hq sign u hu
    have hlow : A.anchor q - 1 ≤ u := by
      have := (abs_le.mp hu).1
      linarith
    have hIu : (A.isolated q).left < u := by
      have := A.left_after q
      have := A.window_room q
      linarith
    have hlog : Real.log ((A.isolated q).narrowing.geometry.epsilon p / Real.sin δ₀) ≤ u := by
      rw [A.epsilon_fixed q p]
      linarith
    exact (Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_lateral_angle_bound (A.isolated q) sign hIu hδ0 hδ0lt hlog).trans hδ0le

/-- Apply the logarithmic maximum principle with affine lateral weights and
the two decaying end cosine barriers. Comparing from both sides identifies
the real limit; their common value then controls the whole inner domain.
The constants use full-domain fixed-label estimates and a local window
modulus, without a common return time to a deeper ordinary box.
Source: 03-separation.tex:1148–1209,1410–1427. -/
theorem separation_terminal_window_limits
    (A : ControlledTerminalFamily V p ell a last) (B : TerminalCauchyWindows A)
    (t : Space n) (window : TerminalOrdinaryWindow A t) : TerminalWindowLimits A t := by
  have actual_family_window_bound (A : ControlledTerminalFamily V p ell a last)
      (B : TerminalCauchyWindows A) (c : ℂ) {δ κ ηp ηm : ℝ} (hδ : 0 < δ)
      (hδπ : δ < Real.pi / 4) (hκ : 0 < κ) (hκδ : κ * (Real.pi / 2 + δ) < Real.pi / 2)
      (hηp : 0 < ηp) (hηm : 0 < ηm)
      (hup : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
        ‖A.corrected q (atHeight true u (((A.isolated q).narrowing.geometry.room true p).good u)) -
          c‖ ≤ ηp)
      (hdown : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
        ‖A.corrected q (atHeight false u (((A.isolated q).narrowing.geometry.room false p).good u)) -
          c‖ ≤ ηm) :
      ∀ᶠ q in atTop, ∀ w ∈ closure (A.window q), w.re = A.anchor q →
        ‖A.corrected q w - c‖ ≤ Real.exp (Hilbert16.PackageProofs.TerminalWindowLimits.windowMajorant δ κ ηp ηm (B.correctedBound + ‖c‖)
          ((A.coordinate q w).re - B.endDistance q) ((A.coordinate q w).re + B.endDistance q)
          (A.coordinate q w)) := by
    have hM : 0 < B.correctedBound + ‖c‖ :=
      add_pos_of_pos_of_nonneg B.correctedBound_positive (norm_nonneg c)
    filter_upwards [hup, hdown, B.window_frontier, B.angle_bound δ hδ,
      B.lateral_angles δ hδ, B.left_end, B.right_end]
      with q hupq hdownq hfrontq hangleq hlatq hleftq hrightq w hw hwre
    have hW : Bornology.IsBounded (A.window q) := by
      apply Hilbert16.PackageProofs.TerminalWindowLimits.bounded_strip_window (A.domain q) (A.anchor q) A.stripHeight
      intro z hz
      obtain ⟨sign, hside⟩ := hz.1
      exact A.strip q sign z hside hz.2
    have hf : DiffContOnCl ℂ (fun z => A.corrected q z - c) (A.window q) :=
      ⟨((B.corrected_holomorphic q).mono inter_subset_left).sub (differentiableOn_const c),
        ((B.corrected_continuous q).mono (closure_mono inter_subset_left)).sub continuousOn_const⟩
    have hζ : DiffContOnCl ℂ (A.coordinate q) (A.window q) := by
      have hd : DifferentiableOn ℂ (A.coordinate q) (closure (A.window q)) :=
        fun x hx => (B.coordinate_holomorphic q x hx).differentiableAt.differentiableWithinAt
      exact ⟨hd.mono subset_closure, hd.continuousOn⟩
    refine Hilbert16.PackageProofs.TerminalWindowLimits.anchored_window_bound hW hf hζ
      (fun sign u => atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u))
      hδ hδπ hκ hκδ hηp hηm hM hangleq ?_ ?_ hfrontq ?_ ?_ hleftq hrightq hw hwre
    · intro z hz
      exact Hilbert16.PackageProofs.TerminalCauchyWindows.terminal_window_re_bound _ _ hz
    · intro z hz
      exact (norm_sub_le _ _).trans (add_le_add
        (B.corrected_bound q z (closure_mono inter_subset_left hz)) le_rfl)
    · intro sign u hu
      cases sign
      · exact hdownq u hu
      · exact hupq u hu
    · intro sign u hu
      have hh := hlatq sign u hu
      cases sign <;> simpa [lateralSign] using hh
  have actual_family_collar_bound (A : ControlledTerminalFamily V p ell a last) :
      ∀ q sign u, (A.isolated q).left < u →
        ‖A.value q (atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u)) -
          (C.coefficient sign (Function.update ell p a)).value
            ((A.isolated q).next.test.ordinary.value
              (atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u)))‖ ≤
        (Hilbert16.PackageProofs.TerminalWindowLimits.terminal_error_modulus A.bound A.precision A.bound_positive.le A.precision_positive).value u := by
    intro q sign u hu
    have heq : A.value q = Hilbert16.Separation.lateralGlue
        (fun side => terminalCoupledDomain (A.isolated q).narrowing.geometry side p)
        (A.isolated q).value := rfl
    rw [heq]
    exact Hilbert16.PackageProofs.TerminalWindowLimits.terminal_good_contour_error (A.isolated q) sign hu A.bound_positive.le
      A.precision_positive (A.constant_bound q) (A.precision_bound q)
  have actual_family_lateral_limits (A : ControlledTerminalFamily V p ell a last)
      (B : TerminalCauchyWindows A) (t : Space n) (window : TerminalOrdinaryWindow A t)
      (sign : Bool) :
      ∀ η : ℝ, 0 < η → ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
        ‖A.corrected q
            (atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u)) -
          A.coefficient sign t‖ ≤ η := by
    intro η hη
    have hη3 : 0 < η / 3 := by linarith
    let c := C.coefficient sign (Function.update ell p a)
    let t' : ComplexSpace n := fun j => (t j : ℂ)
    have ht : t' ∈ c.domain := A.coefficient_room sign window.target_room
    have hc : ContinuousAt c.value t' := (c.analytic t' ht).continuousAt
    obtain ⟨ρ, hρ, hcontinuity⟩ := Metric.continuousAt_iff.mp hc (η / 3) hη3
    have hslow := window.slow_window 1 ρ zero_lt_one hρ
    have hraw := Hilbert16.PackageProofs.TerminalCauchyWindows.error_small_on_windows A.anchor
      (Hilbert16.PackageProofs.TerminalWindowLimits.terminal_error_modulus A.bound A.precision A.bound_positive.le A.precision_positive)
      A.anchors_far hη3
    have hleftfar : Tendsto A.left atTop atTop := by
      apply tendsto_atTop.2
      intro x
      filter_upwards [A.anchors_far.eventually_ge_atTop (x + A.backstep)] with q hq
      exact le_trans (by linarith) (A.left_backstep q)
    have hdecay : Tendsto (fun q => B.correctionConstant * Real.exp (-A.left q))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hleftfar).const_mul B.correctionConstant
    have hcorrection := hdecay.eventually (eventually_lt_nhds hη3)
    filter_upwards [hslow, hraw, hcorrection, B.lateral_covered]
      with q hslowq hrawq hcorrectionq hcoveredq u hu
    let w := atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u)
    have hlow : A.anchor q - 1 ≤ u := by
      have := (abs_le.mp hu).1
      linarith
    have hIu : (A.isolated q).left < u := by
      have := A.left_after q
      have := A.window_room q
      linarith
    have hT1 : ‖A.corrected q w - A.value q w‖ ≤ η / 3 :=
      (B.correction_bound q w).trans hcorrectionq.le
    have hT2 : ‖A.value q w - c.value ((A.isolated q).next.test.ordinary.value w)‖ ≤ η / 3 :=
      (actual_family_collar_bound A q sign u hIu).trans (hrawq u hu)
    have hw : w ∈ closure (A.window q) := hcoveredq sign u hu
    have hwdom : w ∈ closure (A.domain q) := closure_mono inter_subset_left hw
    have hwre : |w.re - A.anchor q| ≤ 1 := by
      rw [Hilbert16.PackageProofs.TerminalCauchyWindows.atHeight_re]
      exact hu
    have hordinary : dist ((A.isolated q).next.test.ordinary.value w) t' < ρ := by
      rw [dist_eq_norm]
      exact hslowq w hwdom hwre
    have hT3 : ‖c.value ((A.isolated q).next.test.ordinary.value w) - c.value t'‖ ≤ η / 3 := by
      simpa only [dist_eq_norm] using (hcontinuity hordinary).le
    have hcoefficient : A.coefficient sign t = c.value t' := rfl
    rw [hcoefficient]
    have hsplit : A.corrected q w - c.value t' =
        (A.corrected q w - A.value q w) +
        ((A.value q w - c.value ((A.isolated q).next.test.ordinary.value w)) +
          (c.value ((A.isolated q).next.test.ordinary.value w) - c.value t')) := by ring
    rw [hsplit]
    have htri1 := norm_add_le (A.corrected q w - A.value q w)
      ((A.value q w - c.value ((A.isolated q).next.test.ordinary.value w)) +
        (c.value ((A.isolated q).next.test.ordinary.value w) - c.value t'))
    have htri2 := norm_add_le
      (A.value q w - c.value ((A.isolated q).next.test.ordinary.value w))
      (c.value ((A.isolated q).next.test.ordinary.value w) - c.value t')
    linarith
  have actual_family_real_limit (A : ControlledTerminalFamily V p ell a last)
      (B : TerminalCauchyWindows A) (t : Space n) (window : TerminalOrdinaryWindow A t)
      (sign : Bool) :
      Tendsto (fun q => A.value q (A.anchor q)) atTop (𝓝 (A.coefficient sign t)) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    let c := A.coefficient sign t
    let M := B.correctedBound + ‖c‖
    have hM : 0 < M := add_pos_of_pos_of_nonneg B.correctedBound_positive (norm_nonneg c)
    obtain ⟨η, δ, hη, hδ, hδπ, hgamma⟩ := Hilbert16.PackageProofs.TerminalWindowLimits.real_window_parameters hM hε sign
    let ηp := if sign then η else M
    let ηm := if sign then M else η
    have hηp : 0 < ηp := by cases sign <;> simp [ηp] <;> positivity
    have hηm : 0 < ηm := by cases sign <;> simp [ηm] <;> positivity
    let κ : ℝ := 1 / 2
    have hκ : 0 < κ := by norm_num [κ]
    have hκδ : κ * (Real.pi / 2 + δ) < Real.pi / 2 := by
      dsimp [κ]
      linarith [Real.pi_pos]
    let β := (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)
    let γ := (Real.log ηp + Real.log ηm) / 2 + |β| * (2 * δ)
    let K := max 0 ((Real.log M - (γ - |β| * (Real.pi / 2 + δ))) /
      Real.cos (κ * (Real.pi / 2 + δ)))
    have hγ : Real.exp γ ≤ ε / 8 := hgamma
    have hside := actual_family_lateral_limits A B t window sign η hη
    have hother : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
        ‖A.corrected q
          (atHeight (!sign) u (((A.isolated q).narrowing.geometry.room (!sign) p).good u)) - c‖ ≤ M := by
      filter_upwards [B.lateral_covered] with q hcovered u hu
      have hw := closure_mono inter_subset_left (hcovered (!sign) u hu)
      exact (norm_sub_le _ _).trans (add_le_add (B.corrected_bound q _ hw) le_rfl)
    have hup : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
        ‖A.corrected q (atHeight true u
          (((A.isolated q).narrowing.geometry.room true p).good u)) - c‖ ≤ ηp := by
      cases sign with
      | false => simpa [ηp, Bool.not] using hother
      | true => simpa [ηp] using hside
    have hdown : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
        ‖A.corrected q (atHeight false u
          (((A.isolated q).narrowing.geometry.room false p).good u)) - c‖ ≤ ηm := by
      cases sign with
      | false => simpa [ηm] using hside
      | true => simpa [ηm, Bool.not] using hother
    have hwindow := actual_family_window_bound A B c hδ hδπ hκ hκδ hηp hηm hup hdown
    have hleft : Tendsto A.left atTop atTop := by
      apply tendsto_atTop.2
      intro x
      filter_upwards [A.anchors_far.eventually_ge_atTop (x + A.backstep)] with q hq
      exact le_trans (by linarith) (A.left_backstep q)
    have hcorrection : Tendsto
        (fun q => B.correctionConstant * Real.exp (-A.left q)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hleft).const_mul B.correctionConstant
    have hcorrection_small := hcorrection.eventually
      (eventually_lt_nhds (show (0 : ℝ) < ε / 4 by positivity))
    have hfactor := Hilbert16.PackageProofs.TerminalWindowLimits.end_barrier_factor B.ends_escape K hκ
    have hfinal : ∀ᶠ q in atTop,
        dist (A.value q (A.anchor q)) (A.coefficient sign t) < ε := by
      filter_upwards [hwindow, hcorrection_small, hfactor] with q hwindowq hcorrectionq hfactorq
      have hanchor : A.left q < A.anchor q := by have := A.window_room q; linarith
      let w : ℂ := (A.anchor q : ℂ)
      have hw : w ∈ A.window q := ⟨B.ray_covered q _ hanchor, by simp [w]⟩
      have hreal : (A.coordinate q w).im = 0 := B.coordinate_real q _ hanchor
      have hmaj : Hilbert16.PackageProofs.TerminalWindowLimits.windowMajorant δ κ ηp ηm M
          ((A.coordinate q w).re - B.endDistance q)
          ((A.coordinate q w).re + B.endDistance q) (A.coordinate q w) =
          γ + 2 * K * Real.exp (-(κ * B.endDistance q)) :=
        Hilbert16.PackageProofs.TerminalWindowLimits.centered_real_window_majorant δ κ ηp ηm M (B.endDistance q) (A.coordinate q w) hreal
      have hcorrected : ‖A.corrected q w - c‖ ≤ ε / 4 := by
        calc
          ‖A.corrected q w - c‖ ≤ Real.exp (Hilbert16.PackageProofs.TerminalWindowLimits.windowMajorant δ κ ηp ηm M
            ((A.coordinate q w).re - B.endDistance q)
            ((A.coordinate q w).re + B.endDistance q) (A.coordinate q w)) :=
              hwindowq w (subset_closure hw) rfl
          _ = Real.exp γ * Real.exp (2 * K * Real.exp (-(κ * B.endDistance q))) := by
            rw [hmaj, Real.exp_add]
          _ ≤ (ε / 8) * 2 := mul_le_mul hγ hfactorq.le (Real.exp_nonneg _) (by positivity)
          _ = ε / 4 := by ring
      have hvaluecorrection : dist (A.value q w) (A.corrected q w) < ε / 4 := by
        rw [dist_comm, dist_eq_norm]
        exact (B.correction_bound q w).trans_lt hcorrectionq
      have htriangle := dist_triangle (A.value q w) (A.corrected q w) c
      have hcorrected_dist : dist (A.corrected q w) c ≤ ε / 4 := by
        rw [dist_eq_norm]; exact hcorrected
      change dist (A.value q w) c < ε
      linarith
    exact eventually_atTop.mp hfinal
  have actual_family_coefficients_equal (A : ControlledTerminalFamily V p ell a last)
      (B : TerminalCauchyWindows A) (t : Space n) (window : TerminalOrdinaryWindow A t) :
      A.coefficient true t = A.coefficient false t :=
    tendsto_nhds_unique (actual_family_real_limit A B t window true)
      (actual_family_real_limit A B t window false)
  have actual_family_inner_limit (A : ControlledTerminalFamily V p ell a last)
      (B : TerminalCauchyWindows A) (t : Space n) (window : TerminalOrdinaryWindow A t) :
      ∀ z : ℕ → ℂ, (∀ q, z q ∈ A.domain q) → (∀ q, (z q).re = A.anchor q) →
        Tendsto (fun q => A.value q (z q)) atTop (𝓝 (A.coefficient true t)) := by
    have hc := actual_family_coefficients_equal A B t window
    let c := A.coefficient true t
    let M := B.correctedBound + ‖c‖
    let δ : ℝ := Real.pi / 8
    let κ : ℝ := 1 / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδπ : δ < Real.pi / 4 := by dsimp [δ]; linarith [Real.pi_pos]
    have hκ : 0 < κ := by norm_num [κ]
    have hκδ : κ * (Real.pi / 2 + δ) < Real.pi / 2 := by
      dsimp [δ, κ]; linarith [Real.pi_pos]
    have hleft : Tendsto A.left atTop atTop := by
      apply tendsto_atTop.2
      intro x
      filter_upwards [A.anchors_far.eventually_ge_atTop (x + A.backstep)] with q hq
      exact le_trans (by linarith) (A.left_backstep q)
    have hcorrection : Tendsto
        (fun q => B.correctionConstant * Real.exp (-A.left q)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hleft).const_mul B.correctionConstant
    intro z hz hre
    apply Metric.tendsto_atTop.2
    intro ε hε
    let η := ε / 8
    have hη : 0 < η := by dsimp [η]; positivity
    have hup := actual_family_lateral_limits A B t window true η hη
    have hdown0 := actual_family_lateral_limits A B t window false η hη
    have hdown : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ 1 →
        ‖A.corrected q (atHeight false u
          (((A.isolated q).narrowing.geometry.room false p).good u)) - c‖ ≤ η := by
      rw [← hc] at hdown0
      exact hdown0
    have hwindow := actual_family_window_bound A B c hδ hδπ hκ hκδ hη hη hup hdown
    let K := max 0 ((Real.log M - Real.log η) / Real.cos (κ * (Real.pi / 2 + δ)))
    have hfactor := Hilbert16.PackageProofs.TerminalWindowLimits.end_barrier_factor B.ends_escape K hκ
    have hsmallcorrection := hcorrection.eventually
      (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by positivity))
    have hfinal : ∀ᶠ q in atTop, dist (A.value q (z q)) (A.coefficient true t) < ε := by
      filter_upwards [hwindow, hfactor, hsmallcorrection] with q hwindowq hfactorq hcorrectionq
      have hw : z q ∈ A.window q := by
        refine ⟨hz q, ?_⟩
        change |(z q).re - A.anchor q| < 1
        rw [hre q]; simp
      have hbound := hwindowq (z q) (subset_closure hw) (hre q)
      have hmajorant := Hilbert16.PackageProofs.TerminalWindowLimits.flat_window_majorant δ κ η M (B.endDistance q) (A.coordinate q (z q))
      rw [hmajorant, Real.exp_add, Real.exp_log hη] at hbound
      have hcorrected : ‖A.corrected q (z q) - c‖ ≤ ε / 4 := by
        calc
          ‖A.corrected q (z q) - c‖ ≤
            η * Real.exp (2 * K * Real.exp (-(κ * B.endDistance q))) := hbound
          _ ≤ η * 2 := mul_le_mul_of_nonneg_left hfactorq.le hη.le
          _ = ε / 4 := by dsimp [η]; ring
      have hvaluecorrection : dist (A.value q (z q)) (A.corrected q (z q)) < ε / 2 := by
        rw [dist_comm, dist_eq_norm]
        exact (B.correction_bound q (z q)).trans_lt hcorrectionq
      have hcorrected_dist : dist (A.corrected q (z q)) c ≤ ε / 4 := by
        rw [dist_eq_norm]; exact hcorrected
      have htriangle := dist_triangle (A.value q (z q)) (A.corrected q (z q)) c
      change dist (A.value q (z q)) c < ε
      linarith
    exact eventually_atTop.mp hfinal
  exact ⟨actual_family_real_limit A B t window, actual_family_inner_limit A B t window⟩

end Packages

/-- Uniqueness of the real limit identifies the two actual coefficient
values at the probed ordinary point. -/
theorem terminal_boundary_values_equal (A : ControlledTerminalFamily V p ell a last)
    (t : Space n) (window : TerminalOrdinaryWindow A t) :
    A.coefficient true t = A.coefficient false t := by
  let B := (Packages.separation_terminal_cauchy_windows A).some
  have h := Packages.separation_terminal_window_limits A B t window
  exact tendsto_nhds_unique (h.real_limits true) (h.real_limits false)

/-- Actual ordinary probes on an open real neighborhood, each approaching its
probed value on the fixed windows about the anchors (the source's exponential
return to the germ point is one such probe; only the windows are read). Each
probe comes with one controlled finite terminal calculation, rather than
arbitrary pointwise eventual bounds on unrelated paths.
Source: 03-separation.tex:1148–1166,1198–1209. -/
structure TerminalProbeSupply (V : PacketPathSupply C D)
    (p : Fin m) (ell : Space m) (a : ℝ) (last : p.val + 1 = m) where
  room : Set (Space n)
  room_open : IsOpen room
  contains_germ : b ∈ room
  family : ∀ t ∈ room, ControlledTerminalFamily V p ell a last
  windows : ∀ t ht, TerminalOrdinaryWindow (family t ht) t

/-- Equality on the supplied open ordinary probe neighborhood gives equality
of the actual lateral analytic germs, using their fixed representatives. -/
theorem terminal_germ_comparison (S : TerminalProbeSupply V p ell a last) :
    (C.tree.array true).coeff (exponentOfCoordinates m (Function.update ell p a)) =
      (C.tree.array false).coeff (exponentOfCoordinates m (Function.update ell p a)) := by
  apply Subtype.ext
  rw [← (C.coefficient true (Function.update ell p a)).coefficient_germ,
    ← (C.coefficient false (Function.update ell p a)).coefficient_germ]
  apply Germ.coe_eq.mpr
  filter_upwards [S.room_open.mem_nhds S.contains_germ] with t ht
  exact terminal_boundary_values_equal (S.family t ht) t (S.windows t ht)

#print axioms Packages.separation_terminal_cauchy_windows
#print axioms Packages.separation_terminal_window_limits
#print axioms terminal_boundary_values_equal
#print axioms terminal_germ_comparison

end Hilbert16.Blueprint
