import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartClock
import Hilbert16.ChartRoomContinuation.ChartExceptional
import Hilbert16.ChartRoomContinuation.ChartLogarithmAxis
import Hilbert16.ChartRoomContinuation.ChartVerticalNode
import Hilbert16.ChartRoomContinuation.FreeAdjacentVertical
import Hilbert16.ChartRoomContinuation.InterpolatedRealBounds
import Hilbert16.ChartRoomContinuation.InterpolatedVerticalGaps
import Hilbert16.ChartRoomContinuation.InterpolatedVerticalNodes
import Hilbert16.ChartRoomContinuation.MixedEstimateAssembly
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.FlagPaths.CxDerived
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.FlagPaths.Uniform
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxAffine
/-! # Real and angular bounds on selected paths with free runs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- A common polylogarithmic bound for finitely many columns of estimates. -/
private theorem common_estimate {α : Type} [Fintype α] {W : α → ℝ → ℝ}
    {Q : α → ℝ → ℝ → ℕ → Prop}
    (large : ∀ a, ∀ᶠ u in atTop, 1 ≤ W a u)
    (mono : ∀ a u K L p q, 1 ≤ W a u → K ≤ L → 0 ≤ L → p ≤ q →
      Q a u K p → Q a u L q)
    (existsBound : ∀ a, ∃ K p, 0 ≤ K ∧ ∀ᶠ u in atTop, Q a u K p) :
    ∃ K p, 0 ≤ K ∧ ∀ᶠ u in atTop, ∀ a, Q a u K p := by
  classical
  choose K p hK hb using existsBound
  have sumNonneg : 0 ≤ ∑ a, K a := Finset.sum_nonneg fun a _ => hK a
  refine ⟨∑ a, K a, ∑ a, p a, sumNonneg, eventually_all.mpr fun a => ?_⟩
  filter_upwards [large a, hb a] with u hu hv
  exact mono a u _ _ _ _ hu (Finset.single_le_sum (fun a _ => hK a) (Finset.mem_univ _))
    sumNonneg (Finset.single_le_sum (fun a _ => Nat.zero_le (p a)) (Finset.mem_univ _)) hv

/-- All mixed-path bounds follow from the calculations at the interleaved
adjacent gaps.
Source: `02-flags.tex:366–407,426–553,793–835`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_mixed_bounds_of_interleaved
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path) (N : ℕ) :
    let D := chartDetermination E t.path I.formula.test.value
      I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic
    InterleavedRealAdjacent t.path N → InterleavedVerticalAdjacent D (N + 2) →
      ∃ S, Nonempty (MixedEstimateBounds t.path D N S) := by
  classical
  intro D realInterleaved verticalInterleaved
  let P := t.path
  let G := t.geometry
  let M := N + 2
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hNM : N ≤ M := Nat.le_add_right _ _
  let f := P.referenceLog
  let gap (i l : Fin m) (u : ℝ) := f i u - f l u
  let U := chartVerticalSlice P
  let g := chartVerticalLog D
  obtain ⟨logGrowth, KR, pR, nonnegR, gapReal⟩ :=
    interpolatedPath_real_bounds_of_interleaved E I rules N realInterleaved
  obtain ⟨KV, pV, nonnegV, vertical⟩ := common_estimate
    (W := P.referenceLog)
    (Q := fun i u K p => ∀ j ≤ i, VJ M (K * f i u * plog p (f i u)) (g i u) (U j u))
    (fun i => (G.reference_diverges i).eventually_ge_atTop 1)
    (fun i u K L p q hf hKL hL hp H j hj => (H j hj).mono (bound_mono hf hKL hL hp))
    (interpolatedPath_verticalNodes E I hM rules)
  have gaps := interpolatedPath_verticalGaps_of_interleaved E I hM rules verticalInterleaved
  let pairs := {a : Fin m × Fin m // a.1 < a.2}
  obtain ⟨KW, pW, nonnegW, gapVertical⟩ := common_estimate
    (W := fun a : pairs => gap a.val.1 a.val.2)
    (Q := fun a u K p => ∀ j ≤ a.val.1,
      VJ M (K * gap a.val.1 a.val.2 u * plog p (gap a.val.1 a.val.2 u))
        (fun v => g a.val.1 u v - g a.val.2 u v) (U j u))
    (fun a => (G.gap_diverges a.val.1 a.val.2 a.property).eventually_ge_atTop 1)
    (fun a u K L p q hf hKL hL hp H j hj => (H j hj).mono (bound_mono hf hKL hL hp))
    (fun a => gaps a.val.1 a.val.2 a.property)
  let K := KR + KV + KW + 2
  let p := pR + pV + pW
  have hK : 0 < K := by dsimp [K]; linarith
  have hK₂ : 2 ≤ K := by dsimp [K]; linarith
  have monoR {x : ℝ} (hx : 1 ≤ x) : KR * x * plog pR x ≤ K * x * plog p x :=
    bound_mono hx (by dsimp [K]; linarith) hK.le (by dsimp [p]; omega)
  have monoV {x : ℝ} (hx : 1 ≤ x) : KV * x * plog pV x ≤ K * x * plog p x :=
    bound_mono hx (by dsimp [K]; linarith) hK.le (by dsimp [p]; omega)
  have monoW {x : ℝ} (hx : 1 ≤ x) : KW * x * plog pW x ≤ K * x * plog p x :=
    bound_mono hx (by dsimp [K]; linarith) hK.le (by dsimp [p]; omega)
  obtain ⟨A, hA, polyexp⟩ := exists_poly_exp_half p
  have Apos : 0 < A := zero_lt_one.trans_le hA
  let error := expModulus (64 * K * A) (by positivity) id tendsto_id
  let Cfree : ℝ := Real.exp 1 * ((M.factorial : ℝ) * 4 ^ M * (1 + K) ^ M)
  let pfree := (p + 1) * M
  have freeGrowth := eventually_all.mpr fun i =>
    (G.reference_diverges i).eventually (eventually_poly_le_exp Cfree pfree)
  have small := eventually_all.mpr fun i =>
    interpolatedPath_vertical_close E I hM (interpolatedPath_verticalNodes E I hM rules i) one_pos
  obtain ⟨mods, exceptional⟩ := interpolatedPath_exceptional_moduli E I rules
  obtain ⟨domain, _, axis⟩ := interpolatedPath_logarithm_axis E I
  have logLarge := eventually_all.mpr fun i => (G.reference_diverges i).eventually_ge_atTop 1
  have gapLarge : ∀ᶠ u in atTop, ∀ a : pairs, 1 ≤ gap a.val.1 a.val.2 u :=
    eventually_all.mpr fun a => (G.gap_diverges a.val.1 a.val.2 a.property).eventually_ge_atTop 1
  have clock := eventually_all.mpr fun i => referenceLog_eventually_ge_clock G i
  have tail := (interpolatedPath_slices_thin G).and
    ((eventually_gt_atTop P.start).and (eventually_gt_atTop G.commonStart))
  have numerical := logLarge.and (gapLarge.and (clock.and tail))
  have analytic := vertical.and (gapVertical.and (freeGrowth.and (small.and (exceptional.and numerical))))
  have ready := logGrowth.and (gapReal.and analytic)
  obtain ⟨S, hS⟩ := eventually_atTop.mp ready
  have logJet {i j : Fin m} {u : ℝ} (hu : S < u) (hj : j ≤ i) :
      VJ M (K * f i u * plog p (f i u)) (g i u) (U j u) := by
    obtain ⟨_, _, hv, _, _, _, _, hl, _⟩ := hS u hu.le
    exact (hv i j hj).mono (monoV (hl i))
  have gapJet {i l j : Fin m} {u : ℝ} (hu : S < u) (hj : j ≤ i) (hil : i < l) :
      VJ M (K * gap i l u * plog p (gap i l u))
        (fun v => g i u v - g l u v) (U j u) := by
    obtain ⟨_, _, _, hg, _, _, _, _, hgap, _⟩ := hS u hu.le
    let a : pairs := ⟨(i, l), hil⟩
    exact (hg a j hj).mono (monoW (hgap a))
  have slices {j : Fin m} {z : ℂ} (hz : z ∈ angularRange P j 4 S) : z.im ∈ U j z.re :=
    abs_lt.mp hz.2
  have reassemble (z : ℂ) : (z.re : ℂ) + Complex.I * z.im = z := by
    rw [mul_comm]; exact Complex.re_add_im z
  have thin {j : Fin m} {u : ℝ} (hu : S < u) (v : ℝ) (hv : v ∈ U j u) : |v| < 1 / 2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, thin, _⟩ := hS u hu.le
    exact thin j v hv
  have smooth {j : Fin m} {u : ℝ} (hu : S < u) (i : Fin m) : VSm (g i u) (U j u) :=
    interpolatedPath_slice_smooth E I (fun v hv => (thin hu v hv).trans (by norm_num)) i
  have offset {i j : Fin m} {z : ℂ} (hz : z ∈ angularRange P j 4 S) (hj : j ≤ i) :
      |z.im| * P.rate i z.re ≤ 4 := by
    obtain ⟨growth, _, _, _, _, _, _, hl, _, _, _, _, start⟩ := hS z.re hz.1.le
    have positive : 0 < P.rate i z.re := by linarith [growth i, hl i]
    have rates : P.rate i z.re ≤ P.rate j z.re := by
      rcases hj.eq_or_lt with rfl | earlier
      · exact le_rfl
      · exact (G.real_rate_order true j j i z.re (by rwa [G.common_start true j]) earlier).le
    exact (le_div_iff₀ positive).mp
      (hz.2.le.trans (div_le_div_of_nonneg_left (by norm_num) positive rates))
  have taylor {j i : Fin m} {z : ℂ} (hz : z ∈ angularRange P j 4 S) (hj : j ≤ i) :
      |(g i z.re z.im).re - f i z.re| ≤ K * f i z.re * plog p (f i z.re) * z.im ^ 2 ∧
      |(g i z.re z.im).im - z.im * P.rate i z.re| ≤ K * f i z.re * plog p (f i z.re) * z.im ^ 2 ∧
      ‖deriv (g i z.re) z.im - Complex.I * (P.rate i z.re : ℂ)‖ ≤
        K * f i z.re * plog p (f i z.re) * |z.im| := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, past, _⟩ := hS z.re hz.1.le
    exact taylor_consequences hM (smooth hz.1 i) (logJet hz.1 hj)
      (by simpa [g, chartVerticalLog] using axis i z.re past)
      (interpolatedPath_vertical_derivative_zero E I i z.re past) (slices hz)
  have arithmetic {i j : Fin m} {z : ℂ} (hz : z ∈ angularRange P j 4 S) (hj : j ≤ i) :
      K * f i z.re * plog p (f i z.re) * z.im ^ 2 ≤ error.value z.re ∧
      K * f i z.re * plog p (f i z.re) * |z.im| ≤ error.value z.re * P.rate i z.re := by
    obtain ⟨hg, _, _, _, _, _, _, hf, _, hc, _⟩ := hS z.re hz.1.le
    obtain ⟨hv, hs, _⟩ := arith_node hK.le (hf i) (hg i) (by norm_num : (0 : ℝ) ≤ 4)
      (offset hz hj) (plog_nonneg (hf i) p) (plog_le_mul_exp polyexp (hf i) (hc i))
    have no : 0 ≤ K * A * Real.exp (-(z.re / 2)) * P.rate i z.re := by
      have positive : 0 ≤ P.rate i z.re := by linarith [hg i, hf i]
      positivity
    change _ ≤ 64 * K * A * Real.exp (-(z.re / 2)) ∧
      _ ≤ 64 * K * A * Real.exp (-(z.re / 2)) * P.rate i z.re
    exact ⟨by nlinarith, by nlinarith⟩
  have gAt (i : Fin m) (z : ℂ) : g i z.re z.im = D.logarithm i z := by
    change D.logarithm i ((z.re : ℂ) + Complex.I * z.im) = _
    rw [reassemble]
  have zDomain {j : Fin m} {z : ℂ} (hz : z ∈ angularRange P j 4 S) : z ∈ D.domain := by
    rw [show D.domain = interpolationStrip 1 from domain]
    exact (thin hz.1 _ (slices hz)).trans (by norm_num)
  have diff {j : Fin m} {z : ℂ} (hz : z ∈ angularRange P j 4 S) (i : Fin m) :
      DifferentiableAt ℝ (D.logarithm i) z :=
    ((D.logarithm_smooth i).differentiableOn (by simp) _ (zDomain hz)).differentiableAt
      (D.domain_open.mem_nhds (zDomain hz))
  refine ⟨S, ⟨{
    constant := K
    constant_positive := hK
    power := p
    error := error
    log_growth := fun i u hu => (hS u hu.le).1 i
    gap_growth := fun i l u hil hu => ((hS u hu.le).2.1 i l hil).2
    gap_jets := fun i l u hil hu => by
      obtain ⟨_, real, _, _, _, _, _, _, large, _⟩ := hS u hu.le
      exact (real i l hil).1.mono (by dsimp [K]; linarith) (by dsimp [p]; omega)
        (large ⟨(i, l), hil⟩)
    angular_real := fun j i z hj hz => by
      rw [← gAt i z]
      exact (taylor hz hj).1.trans (arithmetic hz hj).1
    angular_imaginary := fun j i z hj hz => ?_
    angular_gap := fun j i l z hj hil hz => ?_
    angular_speed := fun j i z hj hz => ?_
    vertical_real_speed := fun j i z hj hz => ?_
    vertical_jets := fun j i r z hj hr₁ hr₂ hz => by
      rw [realJet_eq_iteratedDeriv]
      exact logJet hz.1 hj _ (slices hz) _ hr₁ (hr₂.trans hM)
    vertical_gap_jets := fun j i l r z hj hil hr₁ hr₂ hz => by
      rw [realJet_eq_iteratedDeriv]
      exact gapJet hz.1 hj hil _ (slices hz) _ hr₁ (hr₂.trans hM)
    free_jets := fun j l r z hj hr hz => ?_
    exceptional_error := mods
    exceptional := fun j hj p u hu => ?_ }⟩⟩
  · rw [← gAt i z]
    refine (taylor hz hj).2.1.trans ?_
    calc
      _ = (K * f i z.re * plog p (f i z.re) * |z.im|) * |z.im| := by rw [← sq_abs]; ring
      _ ≤ (error.value z.re * P.rate i z.re) * |z.im| :=
        mul_le_mul_of_nonneg_right (arithmetic hz hj).2 (abs_nonneg _)
      _ = _ := by ring
  · obtain ⟨hg, _, _, _, _, _, _, hf, hgap, hc, _, past, _⟩ := hS z.re hz.1.le
    have eq0 (a : Fin m) : g a z.re 0 = (f a z.re : ℂ) := by
      simpa [g, chartVerticalLog] using axis a z.re past
    have eq1 (a : Fin m) : deriv (g a z.re) 0 = Complex.I * (P.rate a z.re : ℂ) :=
      interpolatedPath_vertical_derivative_zero E I a z.re past
    have hpos : 0 < P.rate j z.re := by linarith [hg j, hf j]
    have hzero : (0 : ℝ) ∈ U j z.re := by
      apply abs_lt.mp
      rw [abs_zero]
      exact div_pos (by norm_num) hpos
    have hdiff (a : Fin m) : DifferentiableAt ℝ (g a z.re) 0 :=
      ((smooth (j := j) hz.1 a).contDiffAt isOpen_Ioo hzero 1).differentiableAt (by norm_num)
    have hT := taylor_consequences hM ((smooth hz.1 i).sub (smooth hz.1 l))
      (gapJet hz.1 hj hil)
      (show g i z.re 0 - g l z.re 0 = (gap i l z.re : ℂ) by
        rw [eq0, eq0]
        exact (Complex.ofReal_sub _ _).symm)
      (show deriv (fun v => g i z.re v - g l z.re v) 0 =
        Complex.I * ((P.rate i z.re - P.rate l z.re : ℝ) : ℂ) by
        change deriv (g i z.re - g l z.re) 0 = _
        rw [deriv_sub (hdiff i) (hdiff l), eq1, eq1]; push_cast; ring)
      (slices hz)
    have gapLE : gap i l z.re ≤ f i z.re := by dsimp [gap]; linarith [hf l]
    have hgap1 := hgap (⟨(i, l), hil⟩ : pairs)
    have poly := (plog_mono hgap1 gapLE p).trans (plog_le_mul_exp polyexp (hf i) (hc i))
    have lower := ((hS z.re hz.1.le).2.1 i l hil).2
    have hA := arith_gap hK.le hgap1 (hg i) (zero_le_one.trans (hf i)) (offset hz hj)
      lower (plog_nonneg hgap1 p) poly (by positivity)
    rw [← gAt i z, ← gAt l z]
    refine hT.2.1.trans (hA.trans ?_)
    have nonneg : 0 ≤ P.rate i z.re - P.rate l z.re := by linarith
    have hcoeff : 16 * K * A * Real.exp (-(z.re / 2)) ≤ error.value z.re := by
      change _ ≤ 64 * K * A * Real.exp (-(z.re / 2))
      nlinarith [show 0 ≤ K * A * Real.exp (-(z.re / 2)) by positivity]
    simpa only [show (4 : ℝ) * K * 4 * A * Real.exp (-(z.re / 2)) =
      16 * K * A * Real.exp (-(z.re / 2)) by ring] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)) nonneg
  · rw [fderiv_im_I (diff hz i)]
    have h := Complex.abs_im_le_norm (deriv (g i z.re) z.im - Complex.I * (P.rate i z.re : ℂ))
    refine le_trans ?_ ((taylor hz hj).2.2.trans (arithmetic hz hj).2)
    change |(deriv (g i z.re) z.im).im - P.rate i z.re| ≤ _
    simpa [Complex.mul_im] using h
  · rw [fderiv_re_I (diff hz i)]
    have h := Complex.abs_re_le_norm (deriv (g i z.re) z.im - Complex.I * (P.rate i z.re : ℂ))
    refine le_trans ?_ ((taylor hz hj).2.2.trans (arithmetic hz hj).2)
    change |(deriv (g i z.re) z.im).re| ≤ _
    simpa [Complex.mul_re] using h
  · let i := F.freeNode l
    obtain ⟨_, _, _, _, hfree, close, _, hf, _⟩ := hS z.re hz.1.le
    have hRe (w : ℝ) (hw : w ∈ U j z.re) : (g i z.re w).re ≤ f i z.re + 1 :=
      by linarith [close i j hj w hw, le_abs_self ((g i z.re w).re - f i z.re)]
    let funFree (z : ℂ) := Complex.exp (P.freeLog z l)
    have holo : DifferentiableOn ℂ funFree Set.univ := by
      intro w hw
      exact (analyticAt_cexp.comp (analyticAt_pi_iff.mp
        (P.freeLog_analytic w (I.entire.symm ▸ hw)) l)).differentiableAt.differentiableWithinAt
    have point : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ (Set.univ : Set ℂ) := mem_univ _
    have hH := iteratedDeriv_horizontal isOpen_univ holo z.im point r
    have hV := iteratedDeriv_vertical isOpen_univ holo z.re point r
    have verticalNorm : ‖iteratedDeriv r (fun w : ℝ => Complex.exp (g i z.re w)) z.im‖ =
        ‖iteratedDeriv r (fun u : ℝ => funFree ((u : ℂ) + Complex.I * z.im)) z.re‖ := by
      have line : (fun w : ℝ => Complex.exp (g i z.re w)) =
          fun w : ℝ => funFree ((z.re : ℂ) + Complex.I * w) := by
        funext w
        exact congrArg Complex.exp (interpolatedPath_vertical_free E I l z.re w)
      rw [line, hH, hV, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    rw [realJet_eq_iteratedDeriv, ← verticalNorm]
    have htwo : Real.exp (2 * f i z.re) ≤ Real.exp (K * f i z.re) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK₂ (zero_le_one.trans (hf i)))
    rcases Nat.eq_zero_or_pos r with rfl | hr₁
    · simp only [iteratedDeriv_zero, Complex.norm_exp]
      exact (Real.exp_le_exp.mpr ((hRe _ (slices hz)).trans (by linarith [hf i]))).trans htwo
    · have hJ := Hilbert16.OneRateLayers.PathSupply.OnPath.vexp_term isOpen_Ioo hK.le (hf i)
        (logJet hz.1 hj) (smooth hz.1 i) hRe z.im (slices hz) r hr₁ (hr.trans hNM)
      refine hJ.trans ?_
      change Cfree * Real.exp (f i z.re) * plog pfree (Real.exp (f i z.re)) ≤ _
      rw [plog_exp]
      calc
        _ = Real.exp (f i z.re) * (Cfree * (1 + f i z.re) ^ pfree) := by ring
        _ ≤ Real.exp (f i z.re) * Real.exp (f i z.re) :=
          mul_le_mul_of_nonneg_left (hfree i) (Real.exp_pos _).le
        _ = Real.exp (2 * f i z.re) := by rw [← Real.exp_add, two_mul]
        _ ≤ _ := htwo
  · have nonneg : 0 ≤ P.enteringExceptional j := by
      rw [FreePath.enteringExceptional, dite_eq_left hj, FreePath.exceptional]
      split
      · norm_num
      · rename_i x hx
        exact Real.log_nonneg (by linarith [P.uncapped_positive _ _ hx])
    exact ((hS u hu.le).2.2.2.2.2.2.1 j hj p).trans (le_add_of_nonneg_left (mul_nonneg hK.le nonneg))

/-- For a saturated flag the selected interpolant has all canonical
estimates on its original path at every order and every later start.
Source: `02-flags.tex:366–407,409–553,793–835`. -/
theorem interpolatedPathEstimates_of_saturated
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {ι : Type} (B : ControlledPacketTests F b R ι)
    (i : ι) (I : InterpolatedMember E (B.test i))
    {A : FlagSequence F} (saturated : Saturated A) (N : ℕ) (S₀ : ℝ) :
    ∃ T, S₀ ≤ T ∧ Nonempty (PathEstimates (B.test i).path
      (fun _ _ => chartDetermination E (B.test i).path I.formula.test.value
        I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic) N 4 T) := by
  have runs : DependentFreeRuns F := dependentFreeRuns_of_saturated saturated
  exact interpolatedPath_member_of_mixed_bounds E B i I N S₀
    (interpolatedPath_mixed_bounds_of_interleaved E I (B.free_rules i) N
      (fun next free lead absent => (absent (runs next free lead)).elim)
      (fun next free lead absent => (absent (runs next free lead)).elim))

/-- The chart's saturated reference flag gives the path estimates for every
selected interpolant, order and later start.
Source: `02-flags.tex:264–288,338–553,793–835`, `04-calculus.tex:755–812`. -/
theorem interpolatedPathEstimates : InterpolatedPathEstimates := by
  intro m n k F b C E R ι B i I saturation N S₀
  obtain ⟨A, saturated⟩ := saturation
  exact interpolatedPathEstimates_of_saturated E B i I saturated N S₀

#print axioms interpolatedPath_mixed_bounds_of_interleaved
#print axioms interpolatedPathEstimates_of_saturated
#print axioms interpolatedPathEstimates

end Hilbert16.FramePolynomial.ChartRoomAssembly
