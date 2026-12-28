import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartLogarithmAxis
import Hilbert16.FlagPaths.CxDerived
import Hilbert16.FlagPaths.CxGood
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # Vertical slices of a selected chart path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- The vertical slice of the width-four angular range at a given column. -/
def chartVerticalSlice {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (j : Fin m) (u : ℝ) : Set ℝ :=
  Ioo (-(4 / P.rate j u)) (4 / P.rate j u)

/-- One logarithm's restriction to a vertical line. -/
def chartVerticalLog {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (D : BandDetermination P) (i : Fin m) (u v : ℝ) : ℂ :=
  D.logarithm i ((u : ℂ) + Complex.I * v)

/-- Eventual finite-order vertical jet control on all slices of the node
and the earlier nodes. Source: `02-flags.tex:389–407,510–547`. -/
def ChartVerticalNodeJets {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (D : BandDetermination P) (N : ℕ) (i : Fin m) : Prop :=
  ∃ K p, 0 ≤ K ∧ ∀ᶠ u in atTop, ∀ j ≤ i,
    VJ N (K * P.referenceLog i u * plog p (P.referenceLog i u))
      (chartVerticalLog D i u) (chartVerticalSlice P j u)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
  {R : PacketRequest m n k b} {t : PacketTest F n b R} (I : InterpolatedMember E t)

local notation "D" => chartDetermination E t.path I.formula.test.value
  I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic

/-- Every angular slice eventually fits in the fixed half strip. Source:
`02-flags.tex:389–398`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_slices_thin (G : AngularGeometry t.path) :
    ∀ᶠ u in atTop, ∀ j (v : ℝ), v ∈ chartVerticalSlice t.path j u →
      |v| < 1 / 2 := by
  refine eventually_all.mpr fun j => ?_
  have limit : Tendsto (fun u => 4 / t.path.rate j u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (G.rate_diverges j)
  filter_upwards [(tendsto_order.mp limit).2 (1 / 2) (by norm_num)] with u h v hv
  exact (abs_lt.mpr hv).trans h

/-- The selected logarithms are smooth on each width-four slice inside
the unit strip. Source: `02-flags.tex:389–398`. -/
theorem interpolatedPath_slice_smooth {j : Fin m} {u : ℝ}
    (inside : ∀ v ∈ chartVerticalSlice t.path j u, |v| < 1) (i : Fin m) :
    VSm (chartVerticalLog D i u) (chartVerticalSlice t.path j u) := by
  obtain ⟨domain, _, _⟩ := interpolatedPath_logarithm_axis E I
  intro r
  have smooth : ContDiffOn ℝ r ((D).logarithm i) (D).domain :=
    ((D).logarithm_smooth i).of_le (by exact_mod_cast le_top)
  have line : ContDiff ℝ r (fun v : ℝ => (u : ℂ) + Complex.I * v) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  refine smooth.comp line.contDiffOn fun v hv => ?_
  rw [domain]
  change |((u : ℂ) + Complex.I * v).im| < 1
  simpa using inside v hv

/-- Finite vertical jets and the exact real axis data give eventual real
part closeness on the angular slices, at every prescribed positive error.
Source: `02-flags.tex:535–547`. -/
theorem interpolatedPath_vertical_close {N : ℕ} (hN : 2 ≤ N) {i : Fin m}
    (jets : ChartVerticalNodeJets D N i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ j ≤ i, ∀ v ∈ chartVerticalSlice t.path j u,
      |(chartVerticalLog D i u v).re - t.path.referenceLog i u| ≤ ε := by
  let G := t.geometry
  let f := t.path.referenceLog i
  obtain ⟨K, p, Knonneg, vertical⟩ := jets
  obtain ⟨threshold, bound⟩ := eventually_plog_div_le
    (16 * K * G.constant ^ 2) p hε
  obtain ⟨_, _, axis⟩ := interpolatedPath_logarithm_axis E I
  filter_upwards [vertical, interpolatedPath_slices_thin G, eventually_gt_atTop G.commonStart,
    (G.reference_diverges i).eventually_ge_atTop threshold, eventually_gt_atTop t.path.start]
    with u hv thin hstart large past
  intro j hj v hvIn
  have start : (G.room true i).start < u := by rwa [G.common_start true i]
  have hi := G.rates_positive true i u start
  have order : t.path.rate i u ≤ t.path.rate j u := by
    rcases hj.eq_or_lt with rfl | hj'
    · exact le_rfl
    · exact (G.real_rate_order true i j i u start hj').le
  have rate := (G.real_rate_bounds true i i u start).1
  have lf : 1 ≤ f u := (G.reference_positive true i i u start).le
  have lw := (abs_lt.mpr hvIn).le.trans (div_le_div_of_nonneg_left (by norm_num) hi order)
  have speedProduct := (le_div_iff₀ hi).mp lw
  have rateProduct := (div_le_iff₀ G.constant_positive).mp rate
  have width : |v| * f u ≤ 4 * G.constant := by
    calc |v| * f u ≤ |v| * (t.path.rate i u * G.constant) :=
          mul_le_mul_of_nonneg_left rateProduct (abs_nonneg _)
      _ = (|v| * t.path.rate i u) * G.constant := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right speedProduct G.constant_positive.le
  have eq0 : chartVerticalLog D i u 0 = (f u : ℂ) := by
    simpa [chartVerticalLog] using axis i u past
  have eq1 : deriv (chartVerticalLog D i u) 0 = Complex.I * (t.path.rate i u : ℂ) :=
    interpolatedPath_vertical_derivative_zero E I i u past
  have asymptotic := taylor_consequences hN
    (interpolatedPath_slice_smooth E I (fun w hw => (thin j w hw).trans (by norm_num)) i)
    (hv j hj) eq0 eq1 hvIn
  refine asymptotic.1.trans ?_
  have poly := plog_nonneg lf p
  have sqWidth := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (zero_le_one.trans lf)) width 2
  have estimate : (K * f u * plog p (f u) * v ^ 2) * f u ≤ ε * f u := by
    calc _ = (K * plog p (f u)) * (|v| * f u) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ (K * plog p (f u)) * (4 * G.constant) ^ 2 :=
        mul_le_mul_of_nonneg_left sqWidth (mul_nonneg Knonneg poly)
      _ = (16 * K * G.constant ^ 2) * plog p (f u) := by ring
      _ ≤ _ := bound _ large
  exact le_of_mul_le_mul_right estimate (zero_lt_one.trans_le lf)

#print axioms interpolatedPath_slices_thin
#print axioms interpolatedPath_slice_smooth
#print axioms interpolatedPath_vertical_close

end Hilbert16.FramePolynomial.ChartRoomAssembly
