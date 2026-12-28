import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.WeightedDomainOpen
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueSmooth
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartCoveredCases
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.CutoffLeading
/-! # Coverage of weighted charge charts on every request -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. Choose the fixed box `B := X.boxRoom` and ordinary jet floor `p := 2`.
After the finite request `R₀` is fixed, collect its labels and domain-use labels in `L₀` and
choose `w := 2 + X.extraWeight + ∑ l ∈ L₀, X.labelWeight l`. The ordinary room inclusion
`hO` and each test's `hpre` put the ordinary values in the chart box. The controlled family's
common bounds and ordinary drift give the common geometry, background, and real-jet controls.
Apply the chart's central, pole, ratio, and presentation estimates at the finitely many labels,
and concatenate their thresholds. The original label and domain-use inclusions pass the same
side-weight bounds to each subrequest.
For terminal uses, `OrdinaryRoomFits` from the empty request on `O` to the original request
with cleared ordinary requirements supplies the actual terminal coefficient domain on the
closure of `O.larger`. The ordinary values lie there by `hpre`; the terminal raw function is
then either absent or the corresponding ordinary coefficient lift. This gives coverage on
the fixed chart box for every fitting room and every controlled family above the chosen floor.
Source: `08-mixed.tex:1138–1183,1216–1224`; `04-calculus.tex:46–50,90–158`. -/

/-- A function holomorphic on a set that contains a ball of radius `2 ρ` is bounded on the concentric
ball of radius `3/2 ρ`. -/
private theorem coverageChart_bound_on_ball {N : ℕ} {f : ComplexSpace N → ℂ}
    {U : Set (ComplexSpace N)} (hf : AnalyticOnNhd ℂ f U) {c : ComplexSpace N} {ρ : ℝ}
    (hρ : 0 < ρ) (hU : Metric.ball c (2 * ρ) ⊆ U) :
    ∃ K : ℝ, ∀ w ∈ Metric.ball c (3 / 2 * ρ), ‖f w‖ ≤ K := by
  have hsub : Metric.closedBall c (3 / 2 * ρ) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hU
  obtain ⟨K, hK⟩ := (isCompact_closedBall c (3 / 2 * ρ)).exists_bound_of_continuousOn
    (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
  exact ⟨K, fun w hw => hK w (Metric.ball_subset_closedBall hw)⟩

/-- The factors of the base presentation of a nonnegative charge are bounded on the chart box. -/
private theorem coverageChart_factor_bound (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ K₁ : ℝ, ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius), ∀ t,
      ‖(X.basePres ν hν).factor t w‖ ≤ K₁ := by
  have h4 : Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆
      (X.basePres ν hν).ordinaryDomain := by
    rw [X.basePres_ordinary, show 2 * (2 * X.radius) = 4 * X.radius by ring]
    exact X.ball_inside
  choose Kt hKt using fun t : Fin (X.basePres ν hν).count =>
    coverageChart_bound_on_ball ((X.basePres ν hν).factor_analytic t) (by linarith [X.radius_pos]) h4
  refine ⟨∑ t, |Kt t|, fun w hw t => ?_⟩
  refine (hKt t w (Metric.ball_subset_ball (by linarith [X.radius_pos]) hw)).trans
    ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun t => |Kt t|) (fun t _ => abs_nonneg _) (Finset.mem_univ t)

/-- The request `R` with ordinary room `O` and side weight floor at least `w`. -/
private def coverageChartRequest {m n k : ℕ} {b : Space n} (R : PacketRequest m n k b)
    (O : OrdinaryRoom n b) (w : ℝ) : PacketRequest m n k b :=
  { R with
    minimumSideWeight := max R.minimumSideWeight w
    minimumSideWeight_positive := lt_of_lt_of_le R.minimumSideWeight_positive (le_max_left _ _)
    ordinary := O }

/-- A test of `R` whose ordinary values on its rooms lie in `O.larger` and whose side weight is at
least `w`, read as a test of `coverageChartRequest R O w`. -/
private def coverageChartTest {m k : ℕ} {F : FlagSignature m k} {n : ℕ} {b : Space n}
    {R : PacketRequest m n k b} (O : OrdinaryRoom n b) (w : ℝ) (T : PacketTest F n b R)
    (hO : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ O.larger)
    (hw : w ≤ T.geometry.sideWeight) :
    PacketTest F n b (coverageChartRequest R O w) where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := max_le T.side_weight_guard hw
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := fun sign j z hz hcut =>
    ⟨(T.full_ordinary_range sign j z hz hcut).1, hO sign j z hz⟩
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

private theorem coverageChart_ordinaryPart {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext i
  simp [complexOrdinaryPart, PacketTest.input]

private theorem coverageChart_factorial_two_pow_pred_le (h : ℕ) (hh : 1 ≤ h) :
    2 ^ (h - 1) ≤ h.factorial := by
  have hfac := Nat.factorial_mul_pow_le_factorial (m := 1) (n := h - 1)
  have heq : 1 + (h - 1) = h := by omega
  rw [heq, Nat.factorial_one] at hfac
  simpa using hfac

private theorem coverageChart_sum_geometric (N : ℕ) :
    (∑ h ∈ (Finset.range (N + 1)).filter (fun h => 1 ≤ h), (1 / (2 : ℝ)) ^ h) ≤ 1 := by
  let s := Finset.range (N + 1)
  have hnot : s.filter (fun h => ¬ 1 ≤ h) = {0} := by
    ext h
    simp only [s, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have hsplit :
      (∑ h ∈ s.filter (fun h => 1 ≤ h), (1 / (2 : ℝ)) ^ h) + 1 =
        ∑ h ∈ s, (1 / (2 : ℝ)) ^ h := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun h => 1 ≤ h), hnot]
    simp [s]
  have hfull : (∑ h ∈ s, (1 / (2 : ℝ)) ^ h) ≤ 2 := by
    simpa [s] using sum_geometric_two_le (N + 1)
  linarith

private theorem coverageChart_norm_realTaylor_sub_real_le {N : ℕ} {reference : ℝ → ℂ}
    {u v C : ℝ} (hv : |v| ≤ 1) (hC : 0 ≤ C)
    (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ C) :
    ‖realTaylor N reference u v - reference u‖ ≤ 2 * C * |v| := by
  let term : ℕ → ℂ := fun h =>
    (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u
  let s := (Finset.range (N + 1)).filter (fun h => 1 ≤ h)
  have hnot : (Finset.range (N + 1)).filter (fun h => ¬ 1 ≤ h) = {0} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have hpoly : realTaylor N reference u v - reference u = ∑ h ∈ s, term h := by
    unfold realTaylor
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun h => 1 ≤ h), hnot]
    simp [s, term, realJet]
  have hgeom := coverageChart_sum_geometric N
  have hterm : ∀ h ∈ s, ‖term h‖ ≤ 2 * C * |v| * (1 / (2 : ℝ)) ^ h := by
    intro h hh
    have hh' : 1 ≤ h := (Finset.mem_filter.mp hh).2
    have hfac : (2 : ℝ) ^ (h - 1) ≤ (h.factorial : ℝ) := by
      exact_mod_cast coverageChart_factorial_two_pow_pred_le h hh'
    have hinv : (1 : ℝ) / (h.factorial : ℝ) ≤ 2 * (1 / (2 : ℝ)) ^ h := by
      calc
        1 / (h.factorial : ℝ) ≤ 1 / (2 : ℝ) ^ (h - 1) :=
          one_div_le_one_div_of_le (by positivity) hfac
        _ = 2 * (1 / (2 : ℝ)) ^ h := by
          have hiden (q : ℕ) : (1 : ℝ) / (2 : ℝ) ^ q =
              2 * (1 / (2 : ℝ)) ^ (q + 1) := by
            rw [one_div_pow, pow_succ]
            norm_num
            ring
          calc
            1 / (2 : ℝ) ^ (h - 1) = 2 * (1 / (2 : ℝ)) ^ ((h - 1) + 1) := hiden _
            _ = 2 * (1 / (2 : ℝ)) ^ h := by rw [Nat.sub_add_cancel hh']
    have hvpow : |v| ^ h ≤ |v| := by
      rw [show h = h - 1 + 1 by omega, pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg v) hv (n := h - 1)) (abs_nonneg v)
    have hcoeff : |v| ^ h / (h.factorial : ℝ) ≤ |v| * (2 * (1 / (2 : ℝ)) ^ h) := by
      calc
        |v| ^ h / (h.factorial : ℝ) ≤ |v| / (h.factorial : ℝ) :=
          div_le_div_of_nonneg_right hvpow (by positivity)
        _ = |v| * (1 / (h.factorial : ℝ)) := by ring
        _ ≤ |v| * (2 * (1 / (2 : ℝ)) ^ h) :=
          mul_le_mul_of_nonneg_left hinv (abs_nonneg v)
    have hnorm : ‖term h‖ =
        (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ := by
      simp [term, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    have hj := hjet h (by
      have hhmem := Finset.mem_filter.mp hh
      have hhN := Finset.mem_range.mp hhmem.1
      omega)
    calc
      ‖term h‖ = (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ := hnorm
      _ ≤ (|v| * (2 * (1 / (2 : ℝ)) ^ h)) * C :=
        mul_le_mul hcoeff hj (norm_nonneg _) (by positivity)
      _ = 2 * C * |v| * (1 / (2 : ℝ)) ^ h := by ring
  calc
    ‖realTaylor N reference u v - reference u‖ = ‖∑ h ∈ s, term h‖ := by rw [hpoly]
    _ ≤ ∑ h ∈ s, ‖term h‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ s, 2 * C * |v| * (1 / (2 : ℝ)) ^ h :=
      Finset.sum_le_sum fun h hh => hterm h hh
    _ = (2 * C * |v|) * ∑ h ∈ s, (1 / (2 : ℝ)) ^ h := by rw [← Finset.mul_sum]
    _ ≤ (2 * C * |v|) * 1 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * C * |v| := by ring

/-- The band backgrounds of a controlled family stay within three times the common bound times the
height of the real reference background, at heights at most one. -/
private theorem coverageChart_drift {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (band : Fin m)
    (z : ℂ) (room : z ∈ ((T.test i).geometry.room sign band).domain)
    (height : |z.im| ≤ 1) (l : Fin m) :
    ‖((T.test i).geometry.determination sign band).background z l -
        ((T.test i).path.referenceBackground z.re l : ℂ)‖ ≤ 3 * T.commonBound * |z.im| := by
  let B := T.backgroundControl i sign band l
  have hdomain : z ∈ B.domain :=
    T.background_domain i sign band l ⟨room, (T.test i).cut_le_re_of_mem_room room⟩
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  have hline : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ B.domain := by simpa [hz] using hdomain
  have hjet : ∀ h, h ≤ R.taylorOrder → ‖realJet h B.reference z.re‖ ≤ T.commonBound := by
    intro h hh
    exact (B.real_jet_bound h (by omega) z.re ⟨z.im, by simpa [hz] using hdomain⟩).trans
      (T.background_bound i sign band l)
  have hcomparison :
      ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
        B.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa [realJet, hz] using B.comparison 0 (by omega) z.re z.im hline
  have hconstant : B.constant ≤ T.commonBound := T.background_bound i sign band l
  have hvalue : B.value z = ((T.test i).geometry.determination sign band).background z l :=
    T.background_value i sign band l room
  have hreference : B.reference z.re = ((T.test i).path.referenceBackground z.re l : ℂ) :=
    T.background_reference i sign band l z.re
  have hC : 0 ≤ T.commonBound := T.commonBound_positive.le
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ |z.im| := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (abs_nonneg z.im) height (n := R.taylorOrder)) (abs_nonneg z.im)
  have hbound : B.constant * |z.im| ^ (R.taylorOrder + 1) ≤ T.commonBound * |z.im| := by
    calc
      B.constant * |z.im| ^ (R.taylorOrder + 1) ≤ T.commonBound * |z.im| ^ (R.taylorOrder + 1) :=
        mul_le_mul_of_nonneg_right hconstant (pow_nonneg (abs_nonneg z.im) _)
      _ ≤ T.commonBound * |z.im| := mul_le_mul_of_nonneg_left hpow hC
  have hgeom := coverageChart_norm_realTaylor_sub_real_le (N := R.taylorOrder) height hC hjet
  have hsplit : B.value z - B.reference z.re =
      (B.value z - realTaylor R.taylorOrder B.reference z.re z.im) +
        (realTaylor R.taylorOrder B.reference z.re z.im - B.reference z.re) := by ring
  have hfirst : ‖B.value z - B.reference z.re‖ ≤ 3 * T.commonBound * |z.im| := by
    calc
      ‖B.value z - B.reference z.re‖ ≤
          B.constant * |z.im| ^ (R.taylorOrder + 1) + 2 * T.commonBound * |z.im| := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add hcomparison hgeom)
      _ ≤ T.commonBound * |z.im| + 2 * T.commonBound * |z.im| := by linarith
      _ = 3 * T.commonBound * |z.im| := by ring
  rw [show ((T.test i).geometry.determination sign band).background z l = B.value z from hvalue.symm,
    show ((T.test i).path.referenceBackground z.re l : ℂ) = B.reference z.re from hreference.symm]
  exact hfirst

/-- The derivative of a shared real reference background is at most the common bound. -/
private theorem coverageChart_deriv {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (i : ι) (r : Fin m) {u : ℝ}
    (hu : (T.test i).geometry.commonStart < u) :
    |deriv (fun v => (T.test i).path.referenceBackground v r) u| ≤ T.commonBound := by
  have hbg : Differentiable ℝ (fun v => (T.test i).path.referenceBackground v r) :=
    (contDiff_pi.mp (T.test i).path.referenceBackground_smooth r).differentiable (by simp)
  have hd := (hbg u).hasDerivAt.ofReal_comp
  have href : (T.backgroundControl i true r r).reference =
      fun v => ((T.test i).path.referenceBackground v r : ℂ) := by
    funext v
    exact T.background_reference i true r r v
  have h := Hilbert16.Separation.controlled_background_reference_jet_bound T i true r r
    (a := 1) (by omega) hu
  rw [href] at h
  simpa only [realJet, Function.iterate_one, hd.deriv, Complex.norm_real, Real.norm_eq_abs] using h

set_option maxHeartbeats 4000000 in
/-- A weighted charge chart covers the far rooms of each controlled family of subrequest tests,
with ordinary rooms satisfying the fit condition in the fixed chart box and with the side-weight
floor chosen after the original finite request.
Source: `08-mixed.tex:1138–1183,1216–1224`; `04-calculus.tex:46–50,90–158`. -/
theorem MixedWeightedChart.coverage_chart (X : MixedWeightedChart word A)
    (array : PairedArray m n b) :
    ChartCoverageAll (X.jet array) X.nodes_pos := by
  classical
  unfold ChartCoverageAll
  refine ⟨X.boxRoom, X.boxRoom_open, X.germ_mem_boxRoom, 2, fun R₀ => ?_⟩
  let L₀ : Finset (Bool × PacketLabel m) :=
    R₀.labels ∪ (R₀.domainUses.map fun u => (u.sign, u.label)).toFinset
  refine ⟨2 + X.extraWeight + ∑ l ∈ L₀, X.labelWeight l, ?_⟩
  intro O hO hfit R' hlabs hdoms _hders hjet ι Tf hrooms hpre hwT
  set w : ℝ := 2 + X.extraWeight + ∑ l ∈ L₀, X.labelWeight l with hwdef
  have hs0 : 0 ≤ ∑ l ∈ L₀, X.labelWeight l := Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hx0 := X.extraWeight_nonneg
  have hlab_le : ∀ l ∈ L₀, X.labelWeight l ≤ w := by
    intro l hl
    have h : X.labelWeight l ≤ ∑ l' ∈ L₀, X.labelWeight l' :=
      Finset.single_le_sum (fun l' _ => X.labelWeight_nonneg l') hl
    rw [hwdef]
    linarith
  have hw2 : 2 + X.extraWeight ≤ w := by rw [hwdef]; linarith
  have hboxBall : ∀ x ∈ X.boxRoom, x ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) :=
    fun x hx => Metric.ball_subset_ball (by linarith [X.radius_pos]) (X.boxRoom_sub hx).2
  let εm : VanishingModulus := {
    value := fun u => max ((Tf.smallJets 0).value u) (Tf.geometry_error.value u)
    nonnegative := fun u => le_max_of_le_left ((Tf.smallJets 0).nonnegative u)
    tends_zero := by simpa using (Tf.smallJets 0).tends_zero.max Tf.geometry_error.tends_zero
  }
  let pw := max Tf.polylogBound Tf.bufferBound
  obtain ⟨Cdrift, hdrift⟩ := Tf.ordinary_room_drift
  let M := max (3 * Tf.commonBound) Cdrift
  have hM : 3 * Tf.commonBound ≤ M := le_max_left _ _
  have hcommon : Tf.commonBound ≤ M := by nlinarith [Tf.commonBound_positive]
  have hctrlAll : ∀ i, ChartControlledTest X.extension X.boxRoom M pw εm (Tf.test i).errorFromStart := by
    intro i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro sign j z hz
      exact hO ((hpre i sign j hz).2)
    · intro sign j z hz l
      exact (hrooms i).1 sign j z hz l
    · intro sign j z hz _hstart _hwidth hheight l
      have hdrift := coverageChart_drift Tf i sign j z hz hheight l
      have himle :
          |(((Tf.test i).geometry.determination sign j).background z l).im| ≤
            ‖((Tf.test i).geometry.determination sign j).background z l -
              ((Tf.test i).path.referenceBackground z.re l : ℂ)‖ := by
        have href : ((Tf.test i).path.referenceBackground z.re l : ℂ).im = 0 := by simp
        calc
          |(((Tf.test i).geometry.determination sign j).background z l).im|
              = |(((Tf.test i).geometry.determination sign j).background z l -
                  ((Tf.test i).path.referenceBackground z.re l : ℂ)).im| := by
                rw [Complex.sub_im, href, sub_zero]
          _ ≤ ‖((Tf.test i).geometry.determination sign j).background z l -
                ((Tf.test i).path.referenceBackground z.re l : ℂ)‖ :=
                Complex.abs_im_le_norm _
      exact himle.trans (hdrift.trans (mul_le_mul_of_nonneg_right hM (abs_nonneg _)))
    · intro idx a _ha0 ha2 u hu hdom
      exact (Tf.ordinary_jet_bound i idx a (ha2.trans hjet) u hdom
        (by rw [← (Tf.test i).geometry_backstep]; exact hu.le)).trans hcommon
    · intro l u hu
      exact (coverageChart_deriv Tf i l hu).trans hcommon
    · intro sign j z hz hheight l
      simp only [PacketTest.errorFromStart_ordinary, PacketTest.errorFromStart_path]
      rw [← (hrooms i).1 sign j z hz l]
      exact (coverageChart_drift Tf i sign j z hz hheight l).trans
        (mul_le_mul_of_nonneg_right hM (abs_nonneg _))
    · exact Tf.free_rules i
    · exact (Tf.geometry_bound i).trans hcommon
    · exact (Tf.buffer_bound i).trans (le_max_right _ _)
    · exact (Tf.polylog_bound i).trans (le_max_left _ _)
    · intro u _
      exact (Tf.errorFromStart_error_le i u).trans (le_max_right _ _)
    · intro u l hu
      have h := Hilbert16.Separation.controlled_background_reference_jet_bound Tf i true l l
        (a := 0) (by omega) hu
      have href : |(Tf.test i).path.referenceBackground u l| ≤ Tf.commonBound := by
        simpa [realJet, Tf.background_reference] using h
      exact href.trans hcommon
    · intro sign j z hz hheight
      exact (hdrift i sign j z hz ((Tf.test i).cut_le_re_of_mem_room hz) hheight).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  set R'' := coverageChartRequest R' O w with hR''
  have hmin : 2 + X.extraWeight ≤ R''.minimumSideWeight := le_trans hw2 (le_max_right _ _)
  obtain ⟨Hc, hHc, hHcov⟩ := X.central_cover R'' hmin M pw εm
  have hpresAll : ∀ l : Bool × PacketLabel m, ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (hν : 0 ≤ X.charge l.2.2), l ∈ L₀ → ∀ T : PacketTest F n b R'',
        ChartControlledTest X.extension X.boxRoom M pw εm T →
        ChartTestRooms X.extension T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ pw → T.geometry.polylogPower ≤ pw →
        (∀ u, T.geometry.error.value u ≤ εm.value u) →
        ∀ (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ),
          l = (sign, ⟨j.castSucc, α⟩) →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          (X.lead.val < j.val → j.val < X.binLimit →
            ∀ q : ℤ, binModulus X.baseExtension X.binNode (T.input z) ∈ binRange q →
              T.input z ∈ (X.rawPres (X.charge l.2.2) hν (bandStage X.binNode j.val) q).extractDomain
                j.val) ∧
          (X.binLimit ≤ j.val →
            T.input z ∈ (X.rawPres (X.charge l.2.2) hν true (X.finalBin l.2.2)).extractDomain j.val) := by
    intro l
    by_cases hν : 0 ≤ X.charge l.2.2
    · by_cases hL : l ∈ L₀
      · by_cases hlate : X.lead.val < l.2.1.val
        · by_cases hlt : l.2.1.val < X.binLimit
          · have hjfin : l.2.1.val < m := lt_of_lt_of_le hlt X.binLimit_le
            let j0 : Fin m := ⟨l.2.1.val, hjfin⟩
            have hjleadF : X.lead < j0 := Fin.lt_iff_val_lt_val.mpr (by simpa [j0] using hlate)
            obtain ⟨eps, heps, hextract⟩ := X.extract_small (X.charge l.2.2) hν
            obtain ⟨K₁, hK₁⟩ := coverageChart_factor_bound X (X.charge l.2.2) hν
            have h2 : X.labelWeight l = (X.basePres (X.charge l.2.2) hν).sideWeight := by
              simp only [MixedWeightedChart.labelWeight, dif_pos hν]
            let P := X.rawPres (X.charge l.2.2) hν false 0
            have hsw : P.sideWeight ≤ R''.minimumSideWeight := by
              have hs : P.sideWeight = (X.basePres (X.charge l.2.2) hν).sideWeight := rfl
              rw [hs, ← h2]
              exact (hlab_le l hL).trans (le_max_right _ _)
            obtain ⟨Ha, hHa, hHarg⟩ := presentation_argument_small P R'' K₁
              (fun T sign j z hz t =>
                hK₁ _ (hboxBall _ (hO (T.room_ordinary_range hz).2)) t)
              (fun t h => (FlagPresentation.le_sideWeight P t h).trans hsw)
              M pw εm heps
            by_cases hjnode : j0 ≤ X.binNode
            · obtain ⟨Hb, hHb, hHband⟩ :=
                X.pole_band (X.charge l.2.2) hν j0 hjleadF hjnode R'' hmin M pw εm
              obtain ⟨Hd, hHd, hHdet⟩ :=
                X.pole_detuning (X.charge l.2.2) hν j0 hjleadF hjnode R'' hmin M pw εm eps heps
              refine ⟨⟨Ha.comparisons ++ Hb.comparisons ++ Hd.comparisons⟩, ?_, ?_⟩
              · intro e he
                rcases List.mem_append.mp he with he | he
                · rcases List.mem_append.mp he with he | he
                  · exact hHa e he
                  · exact hHb e he
                · exact hHd e he
              · intro hν' _hL T hctrl hroomsT hconst hbuf hpoly herr sign j α z hlz hz hready
                cases Subsingleton.elim hν' hν
                have hReadyA : Ha.Ready T.path z.re := fun e he =>
                  hready e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he))))
                have hReadyB : Hb.Ready T.path z.re := fun e he =>
                  hready e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))))
                have hReadyD : Hd.Ready T.path z.re := fun e he =>
                  hready e (List.mem_append.mpr (Or.inr he))
                have hv : j.val = l.2.1.val := by rw [hlz]; rfl
                constructor
                · intro _hlate' _hbin q hq
                  have hj0eq : j = j0 := Fin.ext (by simp [j0, hv])
                  have hbox : complexOrdinaryPart (T.input z) ∈ X.boxRoom := by
                    rw [coverageChart_ordinaryPart T z]
                    exact hO (T.room_ordinary_range hz).2
                  have hpole : j.val ≤ X.binNode.val →
                      (X.poleRatio (X.charge l.2.2) hν).Regular
                          ((X.basePres (X.charge l.2.2) hν).pointAt j.val (T.input z)) ∧
                        poleRatioSector (X.poleInverseRadius (X.charge l.2.2) hν)
                          ((X.poleRatio (X.charge l.2.2) hν).value
                            ((X.basePres (X.charge l.2.2) hν).pointAt j.val (T.input z))) ∧
                        ∃ delta : ℝ, 0 < delta ∧
                          (X.poleLattices (X.charge l.2.2) hν j.val).Separated
                            ((X.poleRatio (X.charge l.2.2) hν).value
                              ((X.basePres (X.charge l.2.2) hν).pointAt j.val (T.input z))) delta ∧
                          X.detuning (X.charge l.2.2) hν j.val (T.input z) ≤ eps * delta := by
                    intro _hjle
                    have hz0 : z ∈ (T.geometry.room sign j0).domain := by simpa [hj0eq] using hz
                    have hband := hHband T hctrl sign z hz0 hReadyB hroomsT
                    have hdet := hHdet T hctrl sign z hz0 hReadyD hroomsT
                    simpa [hj0eq, hlz] using And.intro hband.1 (And.intro hband.2 hdet)
                  have hargs : ∀ t, ¬ (X.basePres (X.charge l.2.2) hν).Early j.val t →
                      ‖(X.basePres (X.charge l.2.2) hν).argument t (T.input z)‖ ≤ eps := by
                    intro t ht
                    exact hHarg T hroomsT hconst hbuf hpoly herr sign j z hz hReadyA t ht
                  exact hextract q j.val (T.input z) (by simpa [hv] using hlate) hbox hq hpole hargs
                · intro hfinal
                  rw [hv] at hfinal
                  exact absurd hfinal (not_le_of_gt hlt)
            · refine ⟨Ha, hHa, ?_⟩
              intro hν' _hL T hctrl hroomsT hconst hbuf hpoly herr sign j α z hlz hz hready
              cases Subsingleton.elim hν' hν
              have hv : j.val = l.2.1.val := by rw [hlz]; rfl
              constructor
              · intro _hlate' _hbin q hq
                have hbox : complexOrdinaryPart (T.input z) ∈ X.boxRoom := by
                  rw [coverageChart_ordinaryPart T z]
                  exact hO (T.room_ordinary_range hz).2
                have hpole : j.val ≤ X.binNode.val →
                    (X.poleRatio (X.charge l.2.2) hν).Regular
                        ((X.basePres (X.charge l.2.2) hν).pointAt j.val (T.input z)) ∧
                      poleRatioSector (X.poleInverseRadius (X.charge l.2.2) hν)
                        ((X.poleRatio (X.charge l.2.2) hν).value
                          ((X.basePres (X.charge l.2.2) hν).pointAt j.val (T.input z))) ∧
                      ∃ delta : ℝ, 0 < delta ∧
                        (X.poleLattices (X.charge l.2.2) hν j.val).Separated
                          ((X.poleRatio (X.charge l.2.2) hν).value
                            ((X.basePres (X.charge l.2.2) hν).pointAt j.val (T.input z))) delta ∧
                        X.detuning (X.charge l.2.2) hν j.val (T.input z) ≤ eps * delta := by
                  intro hjle
                  exfalso
                  exact hjnode (Fin.le_iff_val_le_val.mpr (by simpa [j0, hv] using hjle))
                have hargs : ∀ t, ¬ (X.basePres (X.charge l.2.2) hν).Early j.val t →
                    ‖(X.basePres (X.charge l.2.2) hν).argument t (T.input z)‖ ≤ eps := by
                  intro t ht
                  exact hHarg T hroomsT hconst hbuf hpoly herr sign j z hz hready t ht
                exact hextract q j.val (T.input z) (by simpa [hv] using hlate) hbox hq hpole hargs
              · intro hfinal
                rw [hv] at hfinal
                exact absurd hfinal (not_le_of_gt hlt)
          · by_cases hlast : l.2.1 = Fin.last m
            · exact ⟨⟨[]⟩, fun e he => by simp at he, fun _ _ _ _ _ _ _ _ _ _ j _ _ hlz => by
                exfalso
                have hv : l.2.1.val = m := by simp [hlast, Fin.val_last]
                have hjeq : l.2.1.val = j.val := by rw [hlz]; rfl
                have hjm : j.val < m := j.isLt
                omega⟩
            · have hjfin : l.2.1.val < m := by
                have hle : l.2.1.val ≤ m := Nat.lt_succ_iff.mp l.2.1.isLt
                have hne : l.2.1.val ≠ m := by
                  intro hv
                  apply hlast
                  exact Fin.ext (by simp [Fin.val_last, hv])
                omega
              obtain ⟨δ, hδ, hfinalDom⟩ := X.final_small (X.charge l.2.2) hν (X.finalBin l.2.2)
              obtain ⟨K₁, hK₁⟩ := coverageChart_factor_bound X (X.charge l.2.2) hν
              have h2 : X.labelWeight l = (X.basePres (X.charge l.2.2) hν).sideWeight := by
                simp only [MixedWeightedChart.labelWeight, dif_pos hν]
              let P := X.rawPres (X.charge l.2.2) hν true (X.finalBin l.2.2)
              have hsw : P.sideWeight ≤ R''.minimumSideWeight := by
                have hs : P.sideWeight = (X.basePres (X.charge l.2.2) hν).sideWeight := rfl
                rw [hs, ← h2]
                exact (hlab_le l hL).trans (le_max_right _ _)
              obtain ⟨Ha, hHa, hHarg⟩ := presentation_argument_small P R'' K₁
                (fun T sign j z hz t =>
                  hK₁ _ (hboxBall _ (hO (T.room_ordinary_range hz).2)) t)
                (fun t h => (FlagPresentation.le_sideWeight P t h).trans hsw)
                M pw εm hδ
              refine ⟨Ha, hHa, ?_⟩
              intro hν' _hL T _hctrl hroomsT hconst hbuf hpoly herr sign j α z hlz hz hready
              cases Subsingleton.elim hν' hν
              have hv : j.val = l.2.1.val := by rw [hlz]; rfl
              constructor
              · intro _hlate' hbin
                rw [hv] at hbin
                exact absurd hbin (not_lt_of_ge (le_of_not_gt hlt))
              · intro hfin
                have hbox : complexOrdinaryPart (T.input z) ∈ X.boxRoom := by
                  rw [coverageChart_ordinaryPart T z]
                  exact hO (T.room_ordinary_range hz).2
                have hargs : ∀ t, ¬ (X.basePres (X.charge l.2.2) hν).Early j.val t →
                    ‖(X.basePres (X.charge l.2.2) hν).argument t (T.input z)‖ ≤ δ := by
                  intro t ht
                  exact hHarg T hroomsT hconst hbuf hpoly herr sign j z hz hready t ht
                exact hfinalDom j.val (T.input z) hfin hbox hargs
        · refine ⟨⟨[]⟩, fun e he => by simp at he, ?_⟩
          intro _hν' _hL _T _hctrl _hrooms _hconst _hbuf _hpoly _herr _sign j _α _z hlz _hz _hready
          have hv : j.val = l.2.1.val := by rw [hlz]; rfl
          constructor
          · intro hlate' _
            rw [hv] at hlate'
            exact absurd hlate' hlate
          · intro hfin
            have hle : l.2.1.val ≤ X.lead.val := le_of_not_gt hlate
            have hbl : X.lead.val < X.binNode.val := Fin.lt_def.mp X.lead_lt_binNode
            have hbb : X.binNode.val < X.binLimit := X.binNode_lt_binLimit
            rw [hv] at hfin
            omega
      · exact ⟨⟨[]⟩, fun e he => by simp at he, fun _ hL' => absurd hL' hL⟩
    · exact ⟨⟨[]⟩, fun e he => by simp at he, fun hν' => absurd hν' hν⟩
  choose Hp hHpc hHpcov using hpresAll
  let H : RateThreshold m := ⟨Hc.comparisons ++ L₀.toList.flatMap fun l => (Hp l).comparisons⟩
  have hHcomp : ∀ e ∈ H.comparisons, ChartComparison e := by
    intro e he
    change e ∈ Hc.comparisons ++ L₀.toList.flatMap (fun l => (Hp l).comparisons) at he
    rcases List.mem_append.mp he with he | he
    · exact hHc e he
    · obtain ⟨l, _, he⟩ := List.mem_flatMap.mp he
      exact hHpc l e he
  have hReadyC : ∀ (P : FreePath F) (u : ℝ), H.Ready P u → Hc.Ready P u := fun P u h e he =>
    h e (List.mem_append.mpr (Or.inl he))
  have hReadyP : ∀ l ∈ L₀, ∀ (P : FreePath F) (u : ℝ), H.Ready P u → (Hp l).Ready P u :=
    fun l hl P u h e he =>
      h e (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨l, Finset.mem_toList.mpr hl, he⟩)))
  refine ⟨H, hHcomp, fun i => ?_⟩
  let T := Tf.test i
  have hOi : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ O.larger :=
    fun sign j z hz => (hpre i sign j hz).2
  let T'' := coverageChartTest O w T.errorFromStart hOi (hwT i)
  have hT''rooms : ChartTestRooms X.extension T'' := hrooms i
  have hctrl'' : ChartControlledTest X.extension X.boxRoom M pw εm T'' := hctrlAll i
  have hconst : T''.geometry.constant ≤ M :=
    (Tf.geometry_bound i).trans hcommon
  have hbuf : T''.geometry.bufferPower ≤ pw := (Tf.buffer_bound i).trans (le_max_right _ _)
  have hpoly : T''.geometry.polylogPower ≤ pw := (Tf.polylog_bound i).trans (le_max_left _ _)
  have herr : ∀ u, T''.geometry.error.value u ≤ εm.value u :=
    fun u => (Tf.errorFromStart_error_le i u).trans (le_max_right _ _)
  have hcen : ∀ (sign : Bool) (j : Fin m) (z : ℂ), j ≤ X.lead →
      z ∈ (T.geometry.room sign j).domain → Hc.Ready T.path z.re →
      T.input z ∈ X.centralDomain :=
    fun sign j z hj hz hr => hHcov T'' (fun s j' z' hz' => hO (hOi s j' z' hz')) hT''rooms
      hconst hbuf hpoly herr sign j z hj hz hr
  have coveredRaw {sgn : Bool} {α : PacketLabel m}
      {g : LiftedFunction (FlagLift F) (n + k)} {lift : FlagLift F}
      {x : ComplexSpace (n + k)}
      (hraw : (X.jet array).raw sgn α = g)
      (hr : RepresentativeAt g lift x) :
      ∃ r, ((X.jet array).raw sgn α).tag r = lift ∧
        x ∈ ((X.jet array).raw sgn α).domain r := by
    let rr := hr.cast hraw.symm
    exact ⟨rr.representative, rr.same_lift, rr.contains⟩
  apply ChartCovered.of_requests
  · intro sign j α z hlabel hz hwin _
    have hready := hwin.2
    let β : PacketLabel m := ⟨j.castSucc, α⟩
    let l : Bool × PacketLabel m := (sign, β)
    have hl : l ∈ L₀ := by
      rcases hlabel with hlabel | ⟨u, hu, _, hsign, hlabel, _⟩
      · exact Finset.mem_union_left _ (hlabs hlabel)
      · refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hdoms u hu, ?_⟩))
        exact Prod.ext hsign hlabel
    have hroot : β.1 = 0 → j.val = 0 := by
      intro h
      have hv : β.1.val = 0 := congrArg Fin.val h
      simpa [β] using hv
    have hterminal : β.1 ≠ Fin.last m := by
      intro h
      have hv : j.val = m := by
        have hv' : β.1.val = (Fin.last m).val := congrArg Fin.val h
        simpa [β, Fin.val_last] using hv'
      have hjm : j.val < m := j.isLt
      omega
    by_cases hβroot : β.1 = 0
    · have hj0 : j.val = 0 := hroot hβroot
      have hjlead : j ≤ X.lead := Fin.le_iff_val_le_val.mpr (by omega)
      have hdom := hcen sign j z hjlead hz (hReadyC _ _ hready)
      have hraw : (X.jet array).raw sign β = X.centralLifted := by
        change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
          X.prefixRaw sign β = X.centralLifted
        simp only [mixedRaw, if_pos hβroot]
      have hrep : RepresentativeAt X.centralLifted (flagBandLift T.path j) (T.input z) := by
        refine ⟨flagBandLift T.path j, ?_, rfl⟩
        simpa [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction] using hdom
      exact coveredRaw hraw hrep
    · have hβnotZero : j.castSucc ≠ 0 := by
        intro h
        apply hβroot
        simpa [β] using h
      have hβnotRoot : β.1 ≠ 0 := by simpa [β] using hβnotZero
      by_cases habsent : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign β
      · have hraw : (X.jet array).raw sign β = zeroLifted (FlagLift F) (n + k) := by
          change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
            X.prefixRaw sign β = zeroLifted (FlagLift F) (n + k)
          simp only [mixedRaw, if_neg hβnotRoot, if_pos habsent]
        have hrep : RepresentativeAt (zeroLifted (FlagLift F) (n + k))
            (flagBandLift T.path j) (T.input z) :=
          ⟨flagBandLift T.path j, Set.mem_univ _, rfl⟩
        exact coveredRaw hraw hrep
      · by_cases hjlead : j.val ≤ X.lead.val
        · have hdom := hcen sign j z (Fin.le_iff_val_le_val.mpr hjlead) hz (hReadyC _ _ hready)
          have hrawPrefix : (X.jet array).raw sign β = X.prefixRaw sign β := by
            change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
              X.prefixRaw sign β = X.prefixRaw sign β
            simp only [mixedRaw, if_neg hβnotRoot, if_neg habsent, dif_neg hterminal]
          have hprefix : X.prefixRaw sign β = X.centralLifted := by
            have hjlead' : β.1.val ≤ X.lead.val := by simpa [β] using hjlead
            simp only [MixedWeightedChart.prefixRaw, if_pos hjlead']
          have hrep : RepresentativeAt X.centralLifted (flagBandLift T.path j) (T.input z) := by
            refine ⟨flagBandLift T.path j, ?_, rfl⟩
            simpa [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction]
              using hdom
          exact coveredRaw (hrawPrefix.trans hprefix) hrep
        · have hjlate : X.lead.val < j.val := by omega
          by_cases hν : 0 ≤ X.charge β.2
          · by_cases hbin : j.val < X.binLimit
            · have hpack := hHpcov l hν hl T'' hctrl'' hT''rooms hconst hbuf hpoly herr
                sign j α z rfl hz (hReadyP l hl T.path z.re hready)
              have hlatej : X.lead.val < j.val := hjlate
              obtain ⟨p0, hp0⟩ := exists_mem_binOpen (t := binModulus X.baseExtension X.binNode
                (T.input z)) (by
                  have hsc := flagScales_input_eq_scale X.extension T hz
                    (fun r => (hrooms i).1 sign j z hz r) X.binNode
                  have hpos : 0 < binModulus X.extension X.binNode (T.input z) := by
                    rw [binModulus, hsc, BandDetermination.scale, Complex.norm_exp]
                    exact Real.exp_pos _
                  simpa [binModulus, flagScales, FlagChartExtension.restrict,
                    MixedWeightedChart.extension] using hpos)
              have hthree (q : ℤ) (hq : p0 - 1 ≤ q ∧ q ≤ p0 + 1) :
                  T.input z ∈ (X.rawPres (X.charge l.2.2) hν (bandStage X.binNode j.val) q).extractDomain
                    j.val :=
                hpack.1 hlatej hbin q (binOpen_subset_binRange hq hp0)
              have hop := coverageChart_ordinaryPart T z
              have hval : T.ordinary.value z ∈ X.boxRoom := hO (hOi sign j z hz)
              have hext : complexOrdinaryPart (T.input z) ∈ X.extension.domain := by
                rw [hop]
                exact (X.boxRoom_sub hval).1.1.1.1
              have hann : T.input z ∈ X.binAnnulus p0 := by
                refine ⟨hext, ?_⟩
                simpa [binModulus, flagScales, FlagChartExtension.restrict,
                  MixedWeightedChart.extension] using hp0
              have hmem : T.input z ∈ X.weightedDomain (X.charge l.2.2) hν
                  (bandStage X.binNode j.val) j.val := by
                refine Set.mem_iUnion.mpr ⟨p0, ?_⟩
                exact ⟨⟨⟨hann, hthree (p0 - 1) ⟨by omega, by omega⟩⟩,
                  hthree p0 ⟨by omega, by omega⟩⟩, hthree (p0 + 1) ⟨by omega, by omega⟩⟩
              have hrawPrefix : (X.jet array).raw sign β = X.prefixRaw sign β := by
                change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
                  X.prefixRaw sign β = X.prefixRaw sign β
                simp only [mixedRaw, if_neg hβnotRoot, if_neg habsent, dif_neg hterminal]
              have hnotlead : ¬ β.1.val ≤ X.lead.val := by simpa [β] using not_le_of_gt hjlate
              have hbinβ : β.1.val < X.binLimit := by simpa [β] using hbin
              have hprefix : X.prefixRaw sign β =
                  smoothLifted (FlagLift F) (n + k)
                    (X.weightedDomain _ hν (bandStage X.binNode j.val) j.val)
                    (X.weightedValue _ hν (bandStage X.binNode j.val) j.val j.isLt.le α)
                    (X.isOpen_weightedDomain _ hν _ _)
                    (X.contDiffOn_weightedValue _ hν _ _ _ _) := by
                unfold MixedWeightedChart.prefixRaw
                rw [if_neg hnotlead, dif_pos hν, if_pos hbinβ]
                rfl
              have hrep : RepresentativeAt
                  (smoothLifted (FlagLift F) (n + k)
                    (X.weightedDomain _ hν (bandStage X.binNode j.val) j.val)
                    (X.weightedValue _ hν (bandStage X.binNode j.val) j.val j.isLt.le α)
                    (X.isOpen_weightedDomain _ hν _ _)
                    (X.contDiffOn_weightedValue _ hν _ _ _ _))
                  (flagBandLift T.path j) (T.input z) := by
                refine ⟨flagBandLift T.path j, ?_, rfl⟩
                simpa [smoothLifted] using hmem
              exact coveredRaw (hrawPrefix.trans hprefix) hrep
            · have hpack := hHpcov l hν hl T'' hctrl'' hT''rooms hconst hbuf hpoly herr
                sign j α z rfl hz (hReadyP l hl T.path z.re hready)
              have hdom : T.input z ∈
                  (X.rawPres (X.charge l.2.2) hν true (X.finalBin l.2.2)).extractDomain j.val :=
                hpack.2 (by omega : X.binLimit ≤ j.val)
              have hrawPrefix : (X.jet array).raw sign β = X.prefixRaw sign β := by
                change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
                  X.prefixRaw sign β = X.prefixRaw sign β
                simp only [mixedRaw, if_neg hβnotRoot, if_neg habsent, dif_neg hterminal]
              have hnotlead : ¬ β.1.val ≤ X.lead.val := by simpa [β] using not_le_of_gt hjlate
              have hnotbin : ¬ β.1.val < X.binLimit := by simpa [β] using hbin
              have hprefix : X.prefixRaw sign β =
                  ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
                    ((X.rawPres _ hν true (X.finalBin β.2)).extractDomain β.1.val)
                    ((X.rawPres _ hν true (X.finalBin β.2)).extract β.1.val
                      (Nat.lt_succ_iff.mp β.1.isLt) β.2)
                    ((X.rawPres _ hν true (X.finalBin β.2)).isOpen_extractDomain β.1.val)
                    ((X.rawPres _ hν true (X.finalBin β.2)).analyticOnNhd_extract β.1.val _ β.2) := by
                unfold MixedWeightedChart.prefixRaw
                rw [if_neg hnotlead, dif_pos hν, if_neg hnotbin]
              have hrep : RepresentativeAt
                  (ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
                    ((X.rawPres _ hν true (X.finalBin β.2)).extractDomain β.1.val)
                    ((X.rawPres _ hν true (X.finalBin β.2)).extract β.1.val
                      (Nat.lt_succ_iff.mp β.1.isLt) β.2)
                    ((X.rawPres _ hν true (X.finalBin β.2)).isOpen_extractDomain β.1.val)
                    ((X.rawPres _ hν true (X.finalBin β.2)).analyticOnNhd_extract β.1.val _ β.2))
                  (flagBandLift T.path j) (T.input z) := by
                refine ⟨flagBandLift T.path j, ?_, rfl⟩
                simpa [β, ExactZeroCharts.holomorphicLiftedFunction] using hdom
              exact coveredRaw hrawPrefix (hrep.cast hprefix.symm)
          · have hraw : (X.jet array).raw sign β = X.prefixRaw sign β := by
              change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
                X.prefixRaw sign β = X.prefixRaw sign β
              simp only [mixedRaw, if_neg hβnotRoot, if_neg habsent, dif_neg hterminal]
            have hprefix : X.prefixRaw sign β = zeroLifted (FlagLift F) (n + k) := by
              have hnotlead : ¬ β.1.val ≤ X.lead.val := by simpa [β] using not_le_of_gt hjlate
              simp only [MixedWeightedChart.prefixRaw, if_neg hnotlead, dif_neg hν]
            have hrep : RepresentativeAt (zeroLifted (FlagLift F) (n + k))
                (flagBandLift T.path j) (T.input z) :=
              ⟨flagBandLift T.path j, Set.mem_univ _, rfl⟩
            exact coveredRaw hraw (hrep.cast hprefix.symm)
  · intro u hu hterminal z hz hwin _ _ _
    have hready := hwin.2
    have hroot : u.label.1 ≠ 0 := by
      intro hzero
      have hv : u.label.1.val = 0 := congrArg Fin.val hzero
      have hlast : u.label.1.val = m := by simpa [Fin.val_last] using congrArg Fin.val hterminal
      have hm : 0 < m := X.nodes_pos
      omega
    have hordinary : T.ordinary.value z ∈ O.larger := hOi u.sign u.owner z hz
    have hnot : u ∉ (PacketRequest.empty (m := m) (k := k) O).domainUses := by
      simp [PacketRequest.empty]
    have hNew : PacketRequest.NewLabel ((X.jet array).toCore X.nodes_pos)
        (PacketRequest.empty (m := m) (k := k) O)
        { R₀ with ordinaryDomainRequirements := [] } u.sign u.label := by
      unfold PacketRequest.NewLabel
      exact Or.inr (Or.inl ⟨u, hdoms u hu, hnot, rfl, rfl⟩)
    have hcl := hfit.1 u.sign u.label hterminal hNew
    have hcoeff : T.ordinary.value z ∈
        ((X.jet array).toPacketAtlas.coefficient u.sign (leafExponent u.label hterminal)).domain :=
      hcl (subset_closure hordinary)
    have hordinaryPart : complexOrdinaryPart (T.input z) = T.ordinary.value z :=
      coverageChart_ordinaryPart T z
    by_cases habsent : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) u.sign u.label
    · have hraw : (X.jet array).raw u.sign u.label = zeroLifted (FlagLift F) (n + k) := by
        change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
          X.prefixRaw u.sign u.label = zeroLifted (FlagLift F) (n + k)
        simp only [mixedRaw, if_neg hroot, if_pos habsent]
      have hrep : RepresentativeAt (zeroLifted (FlagLift F) (n + k))
          (some T.path) (T.input z) := ⟨some T.path, Set.mem_univ _, rfl⟩
      exact coveredRaw hraw hrep
    · have hraw : (X.jet array).raw u.sign u.label =
          ordinaryCoefficientLift
            (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array u.sign).coeff
              (exponentOfCoordinates m (leafExponent u.label hterminal))))
            (FlagLift F) := by
        change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
          X.prefixRaw u.sign u.label =
            ordinaryCoefficientLift
              (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array u.sign).coeff
                (exponentOfCoordinates m (leafExponent u.label hterminal))))
              (FlagLift F)
        simp only [mixedRaw, if_neg hroot, if_neg habsent, dif_pos hterminal]
      have hrep : RepresentativeAt
          (ordinaryCoefficientLift
            (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array u.sign).coeff
              (exponentOfCoordinates m (leafExponent u.label hterminal))))
            (FlagLift F)) (some T.path) (T.input z) := by
        refine ⟨some T.path, ?_, rfl⟩
        simpa [ordinaryCoefficientLift, ExactZeroCharts.holomorphicLiftedFunction,
          hordinaryPart, MixedWeightedChart.jet] using hcoeff
      exact coveredRaw hraw hrep

end Hilbert16.MixedLayers
