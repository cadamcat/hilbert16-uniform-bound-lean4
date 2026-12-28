import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.ChargePointMotion
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-!
# Raw growth of the root labels of an additive dispersal
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem additiveRootRoomGrowth_locally_represented_of_eq
    {Tag : Type} {d : ℕ} {g h : LiftedFunction Tag d} {D₀ : Set ℂ}
    {input : ℂ → ComplexSpace d} (heq : g = h) (E : LiftedEvaluation g D₀ input)
    (z : ℂ) (hz : z ∈ D₀) :
    ∃ (W : Set ℂ) (r : h.Representative), IsOpen W ∧ z ∈ W ∧ h.tag r = E.lift ∧
      ∀ w ∈ W ∩ D₀, input w ∈ h.domain r ∧ ∀ word',
        E.jet word' w = complexIndependentJet word' (h.value r) (input w) := by
  cases heq
  exact E.locally_represented z hz

private def additiveRootRoomGrowth_slotDirection {d : ℕ}
    (slot : ComplexDerivativeSlot d) : ComplexSpace d :=
  Pi.single slot.1 (if slot.2 then Complex.I else 1)

private theorem additiveRootRoomGrowth_fderiv_real_eq_complex_apply {d : ℕ}
    {g : ComplexSpace d → ℂ} {y v : ComplexSpace d} (hg : DifferentiableAt ℂ g y) :
    (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  have hrr : fderiv ℝ g y = (fderiv ℂ g y).restrictScalars ℝ := hg.fderiv_restrictScalars ℝ
  rw [hrr]
  rfl

private theorem additiveRootRoomGrowth_fderiv_slice_deriv {d : ℕ}
    {g : ComplexSpace d → ℂ} {x v : ComplexSpace d} (hg : DifferentiableAt ℂ g x) :
    (fderiv ℝ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℂ (fun w : ℂ => x + w • v) 0 := hline.differentiableAt
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]
    exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0) hg0 hline_diff
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  rw [additiveRootRoomGrowth_fderiv_real_eq_complex_apply hg]
  simpa only [Function.comp_def] using hcomp.symm

private theorem additiveRootRoomGrowth_jet_cons_slice {d : ℕ}
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {slot : ComplexDerivativeSlot d}
    {word : List (ComplexDerivativeSlot d)}
    (hf : DifferentiableAt ℂ (complexIndependentJet word f) x) :
    complexIndependentJet (slot :: word) f x =
      deriv (fun w : ℂ => complexIndependentJet word f
        (x + w • additiveRootRoomGrowth_slotDirection slot)) 0 := by
  obtain ⟨j, im⟩ := slot
  simp only [complexIndependentJet, additiveRootRoomGrowth_slotDirection]
  exact additiveRootRoomGrowth_fderiv_slice_deriv hf

private theorem additiveRootRoomGrowth_jet_analyticOnNhd {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (word : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) U := by
  induction word with
  | nil => simpa only [complexIndependentJet] using hf
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (complexIndependentJet word f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U,
        (fderiv ℂ (complexIndependentJet word f) y)
          (additiveRootRoomGrowth_slotDirection (j, im)) =
            complexIndependentJet ((j, im) :: word) f y := by
      intro y hy
      simp only [complexIndependentJet, additiveRootRoomGrowth_slotDirection]
      exact (additiveRootRoomGrowth_fderiv_real_eq_complex_apply (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (complexIndependentJet word f)) U :=
      AnalyticOnNhd.fderiv ih
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (complexIndependentJet word f) y)
          (additiveRootRoomGrowth_slotDirection (j, im))) U :=
      (ContinuousLinearMap.apply ℂ ℂ (additiveRootRoomGrowth_slotDirection (j, im))).comp_analyticOnNhd
        hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (complexIndependentJet word f) y)
          (additiveRootRoomGrowth_slotDirection (j, im)))
        (complexIndependentJet ((j, im) :: word) f) U :=
      fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

private theorem additiveRootRoomGrowth_norm_slotDirection {d : ℕ}
    (slot : ComplexDerivativeSlot d) : ‖additiveRootRoomGrowth_slotDirection slot‖ = 1 := by
  obtain ⟨j, im⟩ := slot
  simp only [additiveRootRoomGrowth_slotDirection, Pi.norm_single]
  by_cases h : im <;> simp [h, Complex.norm_I]

private theorem additiveRootRoomGrowth_jet_bound_of_ball {d : ℕ}
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {R M : ℝ}
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (word : List (ComplexDerivativeSlot d)) {δ : ℝ} (hδ : 0 < δ)
    {y : ComplexSpace d} (hy : y ∈ Metric.ball x (R - word.length * δ)) :
    ‖complexIndependentJet word f y‖ ≤ M / δ ^ word.length := by
  induction word generalizing y with
  | nil =>
    simp only [complexIndependentJet, List.length_nil, Nat.cast_zero, zero_mul,
      sub_zero, pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hlen : ((((j, im) :: word).length : ℕ) : ℝ) = (word.length : ℝ) + 1 := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hlen] at hy
    have hvn : ‖additiveRootRoomGrowth_slotDirection (j, im)‖ = 1 :=
      additiveRootRoomGrowth_norm_slotDirection (j, im)
    have hjetana : AnalyticOnNhd ℂ (complexIndependentJet word f) (Metric.ball x R) :=
      additiveRootRoomGrowth_jet_analyticOnNhd Metric.isOpen_ball hana word
    have hmem0 : dist y x < R - ((word.length : ℝ) + 1) * δ := Metric.mem_ball.mp hy
    have hnn : (0 : ℝ) ≤ ((word.length : ℝ) + 1) * δ :=
      mul_nonneg (by positivity) hδ.le
    have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (by linarith)
    have hdiffAtC : DifferentiableAt ℂ (complexIndependentJet word f) y :=
      (hjetana.differentiableOn).differentiableAt (Metric.isOpen_ball.mem_nhds hUmem)
    have hstep : complexIndependentJet ((j, im) :: word) f y =
        deriv (fun w : ℂ => complexIndependentJet word f
          (y + w • additiveRootRoomGrowth_slotDirection (j, im))) 0 :=
      additiveRootRoomGrowth_jet_cons_slice hdiffAtC
    rw [hstep]
    have hSana : AnalyticOnNhd ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • additiveRootRoomGrowth_slotDirection (j, im)))
        ((fun t : ℂ => y + t • additiveRootRoomGrowth_slotDirection (j, im)) ⁻¹'
          (Metric.ball x R)) := by
      intro t ht
      have hline : AnalyticAt ℂ
          (fun u : ℂ => y + u • additiveRootRoomGrowth_slotDirection (j, im)) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hpt' : y + t • additiveRootRoomGrowth_slotDirection (j, im) ∈ Metric.ball x R := ht
      have hcomp := AnalyticAt.comp (g := complexIndependentJet word f)
        (f := fun u : ℂ => y + u • additiveRootRoomGrowth_slotDirection (j, im)) (x := t)
        (hjetana _ hpt') hline
      simpa only [Function.comp_def] using hcomp
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun t : ℂ => y + t • additiveRootRoomGrowth_slotDirection (j, im)) ⁻¹'
          (Metric.ball x R) := by
      intro t ht
      have htnorm : ‖t‖ ≤ δ := by
        have hmem := Metric.mem_closedBall.mp ht
        simpa [dist_eq_norm] using hmem
      have e : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by ring
      show (fun t : ℂ => y + t • additiveRootRoomGrowth_slotDirection (j, im)) t ∈ Metric.ball x R
      apply Metric.mem_ball.mpr
      have htri : dist (y + t • additiveRootRoomGrowth_slotDirection (j, im)) x ≤
          dist y x + ‖t‖ * ‖additiveRootRoomGrowth_slotDirection (j, im)‖ := by
        have e2 : (y + t • additiveRootRoomGrowth_slotDirection (j, im)) - x =
            (y - x) + t • additiveRootRoomGrowth_slotDirection (j, im) := by abel
        calc
          dist (y + t • additiveRootRoomGrowth_slotDirection (j, im)) x =
              ‖(y + t • additiveRootRoomGrowth_slotDirection (j, im)) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + t • additiveRootRoomGrowth_slotDirection (j, im)‖ := by rw [e2]
          _ ≤ ‖y - x‖ + ‖t • additiveRootRoomGrowth_slotDirection (j, im)‖ := norm_add_le _ _
          _ = dist y x + ‖t‖ * ‖additiveRootRoomGrowth_slotDirection (j, im)‖ := by
            rw [dist_eq_norm, norm_smul]
      rw [hvn] at htri
      have hle : ‖t‖ * 1 ≤ δ * 1 := mul_le_mul_of_nonneg_right htnorm zero_le_one
      have hlδ : (0 : ℝ) ≤ (word.length : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
      linarith
    have hdiffU : DifferentiableOn ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • additiveRootRoomGrowth_slotDirection (j, im)))
        ((fun t : ℂ => y + t • additiveRootRoomGrowth_slotDirection (j, im)) ⁻¹'
          (Metric.ball x R)) := hSana.differentiableOn
    have hdiffCl : DiffContOnCl ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • additiveRootRoomGrowth_slotDirection (j, im)))
        (Metric.ball (0 : ℂ) δ) := hdiffU.diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖(fun t : ℂ => complexIndependentJet word f
          (y + t • additiveRootRoomGrowth_slotDirection (j, im))) z‖ ≤ M / δ ^ word.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by
        have hmem := Metric.mem_sphere.mp hz
        simpa [dist_eq_norm] using hmem
      have hzmem : y + z • additiveRootRoomGrowth_slotDirection (j, im) ∈
          Metric.ball x (R - word.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • additiveRootRoomGrowth_slotDirection (j, im)) x ≤
            dist y x + ‖z‖ * ‖additiveRootRoomGrowth_slotDirection (j, im)‖ := by
          have e2 : (y + z • additiveRootRoomGrowth_slotDirection (j, im)) - x =
              (y - x) + z • additiveRootRoomGrowth_slotDirection (j, im) := by abel
          calc
            dist (y + z • additiveRootRoomGrowth_slotDirection (j, im)) x =
                ‖(y + z • additiveRootRoomGrowth_slotDirection (j, im)) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • additiveRootRoomGrowth_slotDirection (j, im)‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖z • additiveRootRoomGrowth_slotDirection (j, im)‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖additiveRootRoomGrowth_slotDirection (j, im)‖ := by
              rw [dist_eq_norm, norm_smul]
        rw [hvn, hznorm] at htri
        have e : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by ring
        linarith
      exact ih hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiffCl hsphere
    have hpow : (M / δ ^ word.length) / δ = M / δ ^ (word.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy

private theorem additiveRootRoomGrowth_eventually_poly_le_exp (C : ℝ) (P : ℕ) :
    ∀ᶠ y : ℝ in atTop, C * (1 + y) ^ P ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ P * Real.exp (-(1 + y))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|C| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0] with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ P := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have hkey : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) ≤ Real.exp y := by
    have h := hy
    rw [e1] at h
    rw [Real.exp_neg y] at h
    have hmul := mul_le_mul_of_nonneg_right h.le hexp.le
    have heq :
        (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) *
          Real.exp y = (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) := by
      field_simp
    rw [heq] at hmul
    linarith
  have hC : C * (1 + y) ^ P ≤ |C| * (1 + y) ^ P :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hpos
  have hCeq : |C| * (1 + y) ^ P =
      (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) := by
    rw [show |C| * Real.exp 1 * ((1 + y) ^ P * Real.exp (-1)) =
      |C| * (1 + y) ^ P * (Real.exp 1 * Real.exp (-1)) by ring, ← Real.exp_add]
    simp
  have hle : (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) ≤
      (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

private theorem additiveRootRoomGrowth_exists_log_absorb (A c P : ℝ) (hP : 0 < P) :
    ∃ T₀ K₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ K₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G → A + c * L ≤ K₀ * G := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1
    (additiveRootRoomGrowth_eventually_poly_le_exp P 6)
  let T₀ : ℝ := max 1 (max 0 L₀)
  let K₀ : ℝ := |A| + |c|
  refine ⟨T₀, K₀, ?_, ?_, ?_⟩
  · dsimp [T₀]
    exact le_max_left _ _
  · dsimp [K₀]
    positivity
  · intro L G s hTL hs hbuffer
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hTL
    have hL₀' : L₀ ≤ L :=
      (le_max_right 0 L₀).trans ((le_max_right 1 (max 0 L₀)).trans hTL)
    have hpoly := hL₀ L hL₀'
    have hpow : L ^ 6 ≤ (1 + L) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hpolyL : P * L ^ 6 ≤ Real.exp L :=
      (mul_le_mul_of_nonneg_left hpow hP.le).trans hpoly
    have hLfloor : L ≤ Real.exp L / (P * L ^ 5) := by
      rw [le_div_iff₀ (mul_pos hP (by positivity))]
      calc
        L * (P * L ^ 5) = P * L ^ 6 := by ring
        _ ≤ Real.exp L := hpolyL
    have hrpow : Real.rpow L (s + 1) ≤ L ^ 5 := by
      calc
        Real.rpow L (s + 1) ≤ Real.rpow L 5 :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = L ^ 5 := Real.rpow_natCast L 5
    have hdenOld : 0 < P * Real.rpow L (s + 1) :=
      mul_pos hP (Real.rpow_pos_of_pos (by linarith) _)
    have hdenLe : P * Real.rpow L (s + 1) ≤ P * L ^ 5 :=
      mul_le_mul_of_nonneg_left hrpow hP.le
    have hfrac : Real.exp L / (P * L ^ 5) ≤
        Real.exp L / (P * Real.rpow L (s + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hdenOld hdenLe
    have hLG : L ≤ G := hLfloor.trans (hfrac.trans hbuffer)
    have hG1 : 1 ≤ G := hL1.trans hLG
    have hlinear : A + c * L ≤ |A| + |c| * L :=
      add_le_add (le_abs_self A) (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith))
    have hparts : |A| + |c| * L ≤ |A| * G + |c| * G := by
      have hA : |A| ≤ |A| * G := by
        calc
          |A| = |A| * 1 := by ring
          _ ≤ |A| * G := mul_le_mul_of_nonneg_left hG1 (abs_nonneg A)
      have hc : |c| * L ≤ |c| * G := mul_le_mul_of_nonneg_left hLG (abs_nonneg c)
      linarith
    calc
      A + c * L ≤ |A| + |c| * L := hlinear
      _ ≤ |A| * G + |c| * G := hparts
      _ = K₀ * G := by dsimp [K₀]; ring

/- Proof sketch (as `OneRateLayers/Pending/CentralRoomGrowth.lean`, band 0 only; `j.val = 0` is the root
label, `additiveRaw_root`). Constants. `nmax := R.derivatives.sup List.length` for
`R := (additivePrefixPlan hmodel X G word pd R').working`; `C₀` from `additivePoint_motion G X.jetMargin_positive`
(`Pending/ChargePointMotion.lean`); `(Cw, hCw)` from `X.jet_growth word`, `M₁ := max 1 (Cw * (2 + 2 * C₀)^Cw)`
(polynomial in `W`: `(1 + C₀ W + 1)^Cw ≤ (2 + 2 C₀)^Cw W^Cw` for `W ≥ 1`); `G' := T.commonBound`;
`Aa := Real.log M₁ + nmax * Real.log (nmax + 1) + nmax * (m + 1) * (Real.log C₀ + 1) + Cw`,
`cc := nmax * (m + 1) + Cw`; `T₀, K₀` from `exists_log_absorb Aa cc G' T.commonBound_positive`; `U` with
`T.geometry_error.value u ≤ 1` for `u ≥ U`; threshold `H₀ := (List.ofFn fun j => (.logarithm j, T₀)) ++
(.logarithm ⟨m-1,_⟩, Real.exp U) :: allGapComparisons m 0` (family comparisons). At a requested root label,
`z ∈ belowSide` of room `0`, ready, `u := z.re`, `T' := T.test i`, `x₀ := T'.input z`, `Y := additiveChartData G`,
`Y₀ := additiveBaseChartData G`:
(1) `(hE i).raw_jet` and `additiveRaw_root` give `x₀ ∈ additiveCentralDomain X Y` and the jet as
`complexIndependentJet word' f x₀` with `f x := X.jet word (Y.clock0Val x) (Y.clock1Val x) (Y.boundedOrd
(complexOrdinaryPart x))`; `Y.point = Y₀.point` (restriction keeps backgrounds and values: unfold
`additiveChartData`, `restrictAdditiveChartData`, `restrictChartExtension`), so `(Y₀.point x₀).1, .2.1` lie in
`additiveAClockRoom X.threshold X.slope X.angle upper` for some `upper` and `(Y₀.point x₀).2.2 ∈ X.room`.
(2) The ordinary part `complexOrdinaryPart x₀` lies in the plan room, hence in `(additiveChartExtension G).domain ⊆
ball (complexify b) (additiveChartRadius G)` (`additiveRequestPlan_chart`, `restrictChartExtension`).
(3) Scales: `chartBackground_of_evaluation` and `flagScales_input_eq_scale` give `flagScales (additiveChartExtension G)
x₀ l = (T'.geometry.determination sign 0).scale l z` (and `flagScales (additiveBaseExtension D) = flagScales
(additiveChartExtension G)`: same backgrounds); `‖scale l z‖ ≤ Real.exp (L_l u + error u) ≤ W := Real.exp (L₀ u + 1)`
(gap readiness `L_l ≤ L₀`, `error ≤ 1` beyond `exp U`).
(4) For `x ∈ ball x₀ r`, `r := 1 / (C₀ W)^(m+1)`: `additivePoint_motion` puts the ordinary part in
`Y₀.ordinaryDomain`, both clocks and the bounded point within `X.jetMargin` of those of `x₀`, so
`Y₀.point x ∈ additiveJetRoom X.jetMargin X.threshold X.slope X.angle X.room upper` (`Metric.mem_thickening_iff` with
the centre `Y₀.point x₀`); `X.jet_analytic` composed with `analyticAt_additiveChartPoint` (for `Y₀`) gives `f`
analytic on the ball, and `X.jet_growth` with `‖Q‖ ≤ ‖Q₀‖ + 1 ≤ C₀ W + 1` gives `‖f x‖ ≤ M₁ W^Cw`.
(5) `complexIndependentJet_bound_of_ball` (`Hilbert16/ExactZeroCharts/ComplexJetCauchy.lean`) with
`δ := r / (Nw + 1)`, `Nw := word'.length ≤ nmax`, at `y = x₀`: `‖jet‖ ≤ M₁ W^Cw ((Nw + 1) / r)^Nw`, so
`logPlusNorm jet ≤ Aa + cc * L₀ u` (`Real.log_le_log`, `Real.log_mul`, `Real.log_pow`, `Real.log_exp`).
(6) `T'.geometry.inward_buffer sign 0 z hz.1 hz.2` gives `Real.exp (L₀ u) / (G' * Real.rpow (L₀ u) (sidePower + 1))
≤ Re scale 0 z` (`sidePower ≤ 4`, `L₀ u ≥ T₀`); conclude with `exists_log_absorb`. -/
set_option maxHeartbeats 0 in
/-- The raw jets of the root labels of a re-evaluated additive jet grow on band 0 below its side at
one constant and threshold of the family: Cauchy estimates on complex balls of radius
`exp (-C L₀)` about the test input with the polynomial growth of the charge-data jets.
Source: `07-regular.tex:528–557`; `06-additive.tex:1209–1230`. -/
theorem additive_rootRoomGrowth (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (pd : AdditivePrefixData F n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) (T.test i))
    (hE : ∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
      (T.test i) (seed i) (E' i)) :
    RawRoomGrowthOn T E' fun _ j _ => j.val = 0 := by
  let Rw := (additivePrefixPlan hmodel X G word pd R').working
  let nmax : ℕ := Rw.derivatives.sup List.length
  let δ : ℝ := min (X.jetMargin / 2) 1
  have hδ : 0 < δ := lt_min (half_pos X.jetMargin_positive) zero_lt_one
  have hδmargin : δ ≤ X.jetMargin / 2 := min_le_left _ _
  have hδone : δ ≤ 1 := min_le_right _ _
  have hδtwice : δ + δ ≤ X.jetMargin := by linarith
  obtain ⟨C₀, hC₀, hmotion⟩ := additivePoint_motion G hδ
  obtain ⟨Cw, hCw, hgrowth⟩ := X.jet_growth word
  let C₁ : ℝ := 2 + 2 * C₀
  let M₁ : ℝ := max 1 (Cw * C₁ ^ Cw)
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  let Aa : ℝ := Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
    (nmax : ℝ) * ((m : ℝ) + 1) * (Real.log C₀ + 1) + Cw
  let cc : ℝ := (nmax : ℝ) * ((m : ℝ) + 1) + Cw
  obtain ⟨T₀, K₀, hT₀, hK₀, habsorb⟩ :=
    additiveRootRoomGrowth_exists_log_absorb Aa cc T.commonBound T.commonBound_positive
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  have hm : 0 < m := additiveMap_nodes_pos hmodel G
  let root : Fin m := ⟨0, hm⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  let H₀ : RateThreshold m := ⟨
    T.threshold.comparisons.map (fun e => (e.1, max e.2 0)) ++
      [(.logarithm root, T₀), (.logarithm last, Real.exp U)]⟩
  have hH₀ : ∀ e ∈ H₀.comparisons,
      ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
      [(.logarithm root, T₀), (.logarithm last, Real.exp U)] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, ht, rfl⟩
    · rcases List.mem_cons.mp he with heRoot | heLast
      · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons root
        have heRoot' : e.1 = .logarithm root := congrArg Prod.fst heRoot
        exact ⟨t, ht, heRoot'.trans hte.symm⟩
      · have heLast' : e.1 = .logarithm last :=
          congrArg Prod.fst (List.mem_singleton.mp heLast)
        obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
        exact ⟨t, ht, heLast'.trans hte.symm⟩
  refine ⟨K₀, H₀, hK₀, hH₀, ?_⟩
  intro i sign j α hlabel hjroot word' hword z hz admitted hready
  let T' := T.test i
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hzRoom : z ∈ (T'.geometry.room sign j).domain :=
    BandRoom.belowSide_subset_domain _ hz
  have hseedDomain : z ∈ (seed i).domain sign label :=
    by rwa [← (hE i).domain]
  have hj : j = root := Fin.ext (by simpa [root] using hjroot)
  have hlabelRoot : label = PacketLabel.root m := by
    subst j
    ext
    · simp [label, root, PacketLabel.root]
    · have hα : α = Fin.elim0 := Subsingleton.elim _ _
      cases hα
      rfl
  let J := (additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)
  have hrawcentral : J.raw sign label = additiveCentral X (additiveChartData G) word := by
    change additiveRaw X (additiveChartData G) word (additiveTree X G word pd) pd.raw sign label = _
    rw [hlabelRoot]
    exact additiveRaw_root X (additiveChartData G) word (additiveTree X G word pd) pd.raw sign
  obtain ⟨V, rRep, hVopen, hzV, htag, hrep⟩ :=
    additiveRootRoomGrowth_locally_represented_of_eq hrawcentral
      ((seed i).raw sign label) z hseedDomain
  have hrepAt := hrep z ⟨hzV, hseedDomain⟩
  let T'' := T.test i
  let x₀ : ComplexSpace (n + k) := T''.input z
  let Y := additiveChartData G
  let Y₀ := additiveBaseChartData G
  have hpointEq : ∀ x, Y.point x = Y₀.point x := by
    intro x
    rfl
  let f : ComplexSpace (n + k) → ℂ := fun x =>
    X.jet word ((Y₀.point x).1) ((Y₀.point x).2.1) ((Y₀.point x).2.2)
  have hvalue : (additiveCentral X Y word).value rRep = f := by
    funext x
    change X.jet word ((Y.point x).1) ((Y.point x).2.1) ((Y.point x).2.2) =
      X.jet word ((Y₀.point x).1) ((Y₀.point x).2.1) ((Y₀.point x).2.2)
    exact congrArg (fun p : ℂ × ℂ × ComplexSpace a => X.jet word p.1 p.2.1 p.2.2)
      (hpointEq x)
  have hjetId : ∀ w', ((E' i).raw sign label).jet w' z = complexIndependentJet w' f x₀ := by
    intro w'
    calc
      ((E' i).raw sign label).jet w' z = ((seed i).raw sign label).jet w' z :=
        (hE i).raw_jet sign label w' z hseedDomain
      _ = complexIndependentJet w' ((additiveCentral X Y word).value rRep) x₀ := by
        simpa [x₀, hrawcentral] using hrepAt.2 w'
      _ = complexIndependentJet w' f x₀ := by rw [hvalue]
  have hxCentral : x₀ ∈ additiveCentralDomain X Y := by
    have hdom := hrepAt.1
    change x₀ ∈ (additiveCentral X Y word).domain rRep at hdom
    simpa only [additiveCentral, ExactZeroCharts.holomorphicLiftedFunction] using hdom
  have hOrd : complexOrdinaryPart x₀ ∈ Y.ordinaryDomain := hxCentral.1
  have hOrdRestrict := restrictAdditiveChartData_ordinaryDomain Y₀
    (additiveChartRadius G) (additiveChartRadius_pos G) hOrd
  have hOrdBase : complexOrdinaryPart x₀ ∈ Y₀.ordinaryDomain := hOrdRestrict.1
  have hChartBall : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveChartRadius G) :=
    hOrdRestrict.2
  have hpassage : Y₀.point x₀ ∈ additivePassageDomain X := by
    simpa only [hpointEq x₀] using hxCentral.2
  rcases hpassage with ⟨hclock, hbounded⟩
  have hupperExists : ∃ upper : Bool,
      ((Y₀.point x₀).1, (Y₀.point x₀).2.1) ∈
        additiveAClockRoom X.threshold X.slope X.angle upper := by
    rcases hclock with hclock | hclock
    · exact ⟨true, hclock⟩
    · exact ⟨false, hclock⟩
  let upper : Bool := Classical.choose hupperExists
  have hclock₀ := Classical.choose_spec hupperExists
  have hbaseScales : ∀ l, flagScales (additiveBaseExtension D) x₀ l =
      (T''.geometry.determination sign j).scale l z := by
    intro l
    have hbg := chartBackground_of_evaluation
      (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G) (E' i)
      sign j z hzRoom
    have h := flagScales_input_eq_scale (additiveChartExtension G) T'' hzRoom hbg l
    calc
      flagScales (additiveBaseExtension D) x₀ l = flagScales (additiveChartExtension G) x₀ l := by rfl
      _ = (T''.geometry.determination sign j).scale l z := by simpa [x₀] using h
  have hpathStart : T''.path.start < z.re := by
    have hzstart := hzRoom.1
    rw [T''.geometry.common_start] at hzstart
    exact lt_of_le_of_lt T''.geometry.path_start hzstart
  have hlastEq : T''.path.smallestNode = last := by
    apply Fin.ext
    have hlast := T''.path.smallest_last
    simp only [last]
    omega
  have hreadyLast : Real.exp U ≤ T''.path.referenceLog last z.re := by
    have h := hready (.logarithm last, Real.exp U) (by
      change (.logarithm last, Real.exp U) ∈
        T.threshold.comparisons.map (fun e => (e.1, max e.2 0)) ++
          [(.logarithm root, T₀), (.logarithm last, Real.exp U)]
      simp)
    change Real.exp U ≤ T''.path.referenceLog last z.re at h
    exact h
  have hzU : U ≤ z.re := by
    rw [← hlastEq, T''.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr : T''.geometry.error.value z.re ≤ 1 := by
    exact (T.geometry_error_bound i z.re (T''.cut_le_re_of_mem_room hzRoom)).trans (hU z.re hzU).le
  have hLj : 1 < T''.path.referenceLog j z.re :=
    T''.geometry.reference_positive sign j j z.re hzRoom.1
  have hLnonneg : 0 ≤ T''.path.referenceLog j z.re := by linarith
  have hLjready : T₀ ≤ T''.path.referenceLog j z.re := by
    have h := hready (.logarithm root, T₀) (by
      change (.logarithm root, T₀) ∈
        T.threshold.comparisons.map (fun e => (e.1, max e.2 0)) ++
          [(.logarithm root, T₀), (.logarithm last, Real.exp U)]
      simp)
    change T₀ ≤ T''.path.referenceLog root z.re at h
    simpa [hj] using h
  let W : ℝ := Real.exp (T''.path.referenceLog j z.re + 1)
  have hW : 1 ≤ W := by
    calc
      1 = Real.exp 0 := by simp
      _ ≤ Real.exp (T''.path.referenceLog j z.re + 1) :=
        Real.exp_le_exp.mpr (by linarith)
  have hscales : ∀ l, ‖flagScales (additiveBaseExtension D) x₀ l‖ ≤ W := by
    intro l
    have hjl : j ≤ l := by omega
    have hgap : T''.path.referenceLog l z.re ≤ T''.path.referenceLog j z.re := by
      by_cases heq : j = l
      · subst l
        rfl
      · have hjl' : j < l := by
          apply Fin.lt_def.mpr
          have hleval := Fin.le_def.mp hjl
          have hneval : j.val ≠ l.val := by
            intro heqval
            exact heq (Fin.ext heqval)
          omega
        obtain ⟨e, he, heqExpr⟩ := T.gap_comparisons j l hjl'
        have heH : (e.1, max e.2 0) ∈ H₀.comparisons := by
          change (e.1, max e.2 0) ∈
            T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
              [(.logarithm root, T₀), (.logarithm last, Real.exp U)]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
        have h := hready (e.1, max e.2 0) heH
        change max e.2 0 ≤ e.1.eval T''.path z.re at h
        rw [heqExpr] at h
        change max e.2 0 ≤ T''.path.referenceLog j z.re +
          (-1) * T''.path.referenceLog l z.re at h
        linarith [le_max_right e.2 0]
    rw [hbaseScales l, BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hangular := T''.geometry.angular_real sign j l z hjl hzRoom
    have hlogupper : ((T''.geometry.determination sign j).logarithm l z).re ≤
        T''.path.referenceLog l z.re + T''.geometry.error.value z.re := by
      have h := (abs_le.mp hangular).2
      linarith
    calc
      ((T''.geometry.determination sign j).logarithm l z).re ≤
          T''.path.referenceLog l z.re + T''.geometry.error.value z.re := hlogupper
      _ ≤ T''.path.referenceLog j z.re + 1 := add_le_add hgap herr
  have hmotionAt : ∀ x, x ∈ Metric.ball x₀ (1 / (C₀ * W) ^ (m + 1)) →
      complexOrdinaryPart x ∈ Y₀.ordinaryDomain ∧
        ‖(Y₀.point x).1 - (Y₀.point x₀).1‖ < δ ∧
        ‖(Y₀.point x).2.1 - (Y₀.point x₀).2.1‖ < δ ∧
        ‖(Y₀.point x).2.2 - (Y₀.point x₀).2.2‖ < δ ∧
        ‖(Y₀.point x₀).2.1‖ ≤ C₀ * W := by
    intro x hx
    have hxnorm : ‖x - x₀‖ < 1 / (C₀ * W) ^ (m + 1) := by
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hx
    exact hmotion W hW x₀ x hChartBall hscales hxnorm
  have hjetRoomAt : ∀ x, x ∈ Metric.ball x₀ (1 / (C₀ * W) ^ (m + 1)) →
      Y₀.point x ∈ additiveJetRoom X.jetMargin X.threshold X.slope X.angle X.room upper := by
    intro x hx
    let p := Y₀.point x
    let p₀ := Y₀.point x₀
    have hmoves := hmotionAt x hx
    have hq : ‖p.1 - p₀.1‖ < δ := by simpa [p, p₀] using hmoves.2.1
    have hQ : ‖p.2.1 - p₀.2.1‖ < δ := by simpa [p, p₀] using hmoves.2.2.1
    have hw : ‖p.2.2 - p₀.2.2‖ < δ := by simpa [p, p₀] using hmoves.2.2.2.1
    change (p.1, p.2.1) ∈ Metric.thickening X.jetMargin
        (additiveAClockRoom X.threshold X.slope X.angle upper) ∧
      p.2.2 ∈ Metric.thickening X.jetMargin X.room
    constructor
    · apply Metric.mem_thickening_iff.mpr
      refine ⟨(p₀.1, p₀.2.1), hclock₀, ?_⟩
      rw [dist_eq_norm]
      have hsub : (p.1, p.2.1) - (p₀.1, p₀.2.1) =
          (p.1 - p₀.1, 0) + (0, p.2.1 - p₀.2.1) := by ext <;> simp
      rw [hsub]
      calc
        ‖(p.1 - p₀.1, 0) + (0, p.2.1 - p₀.2.1)‖ ≤
            ‖(p.1 - p₀.1, 0)‖ + ‖(0, p.2.1 - p₀.2.1)‖ := norm_add_le _ _
        _ = ‖p.1 - p₀.1‖ + ‖p.2.1 - p₀.2.1‖ := by simp
        _ < δ + δ := add_lt_add hq hQ
        _ ≤ X.jetMargin := hδtwice
    · apply Metric.mem_thickening_iff.mpr
      refine ⟨p₀.2.2, hbounded, ?_⟩
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hw (by linarith [hδmargin])
  have hradiusDen : 0 < (C₀ * W) ^ (m + 1) := by positivity
  let r : ℝ := 1 / (C₀ * W) ^ (m + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ r) := by
    intro x hx
    have hja := X.jet_analytic word upper (Y₀.point x) (hjetRoomAt x (by simpa [r] using hx))
    have hpa := analyticAt_additiveChartPoint Y₀ x (hmotionAt x (by simpa [r] using hx)).1
    change AnalyticAt ℂ (fun y => X.jet word
      ((Y₀.point y).1) ((Y₀.point y).2.1) ((Y₀.point y).2.2)) x
    exact hja.comp hpa
  have hbnd : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M₁ * Real.rpow W Cw := by
    intro x hx
    have hmoves := hmotionAt x (by simpa [r] using hx)
    have hroom := hjetRoomAt x (by simpa [r] using hx)
    let p := Y₀.point x
    have hQnorm : ‖p.2.1‖ ≤ C₀ * W + 1 := by
      have htriangle : ‖p.2.1‖ ≤ ‖p.2.1 - (Y₀.point x₀).2.1‖ +
          ‖(Y₀.point x₀).2.1‖ := by
        calc
          ‖p.2.1‖ = ‖(p.2.1 - (Y₀.point x₀).2.1) + (Y₀.point x₀).2.1‖ := by
            congr 1 <;> abel
          _ ≤ ‖p.2.1 - (Y₀.point x₀).2.1‖ + ‖(Y₀.point x₀).2.1‖ := norm_add_le _ _
      have hdiff := hmoves.2.2.1
      have hcenter := hmoves.2.2.2.2
      linarith [hδone]
    have hbase : 1 + ‖p.2.1‖ ≤ C₁ * W := by
      have hprod : 1 ≤ C₀ * W := by
        have := mul_le_mul hC₀ hW (by norm_num) (by positivity)
        nlinarith
      dsimp [C₁]
      nlinarith [hQnorm, hW]
    have hpow := Real.rpow_le_rpow (by positivity) hbase hCw.le
    have hfactor : Real.rpow (C₁ * W) Cw = Real.rpow C₁ Cw * Real.rpow W Cw :=
      Real.mul_rpow hC₁.le (by linarith [hW])
    have hcoeff : Cw * Real.rpow C₁ Cw ≤ M₁ := by
      dsimp [M₁, C₁]
      exact le_max_right _ _
    have hWpow : 0 ≤ Real.rpow W Cw := Real.rpow_nonneg (by linarith [hW]) _
    have hgrowth := hgrowth upper p.1 p.2.1 p.2.2 hroom
    calc
      ‖f x‖ ≤ Cw * Real.rpow (1 + ‖p.2.1‖) Cw := by
        simpa [f, p, AdditiveChartData.point] using hgrowth
      _ ≤ Cw * Real.rpow (C₁ * W) Cw := mul_le_mul_of_nonneg_left hpow hCw.le
      _ = (Cw * Real.rpow C₁ Cw) * Real.rpow W Cw := by rw [hfactor]; ring
      _ ≤ M₁ * Real.rpow W Cw := mul_le_mul_of_nonneg_right hcoeff hWpow
  let N : ℝ := word'.length
  let δjet : ℝ := r / (N + 1)
  have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
  have hN1 : 0 < N + 1 := by linarith
  have hδjet : 0 < δjet := by dsimp [δjet]; positivity
  have hwordle : word'.length ≤ Rw.derivatives.sup List.length := Finset.le_sup hword
  have hNle : N ≤ (nmax : ℝ) := by
    dsimp [N, nmax, Rw]
    exact_mod_cast hwordle
  have hNδlt : N * δjet < r := by
    have hfrac : N / (N + 1) < 1 := (div_lt_one hN1).2 (by linarith)
    calc
      N * δjet = r * (N / (N + 1) : ℝ) := by dsimp [δjet]; ring
      _ < r * 1 := mul_lt_mul_of_pos_left hfrac hr
      _ = r := by ring
  have hcenter : x₀ ∈ Metric.ball x₀ (r - N * δjet) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using (sub_pos.mpr hNδlt)
  have hcauchy := additiveRootRoomGrowth_jet_bound_of_ball hana hbnd word' hδjet
    (y := x₀) hcenter
  let Q : ℝ := (N + 1) / r
  have hrecip : 1 / δjet ^ word'.length = Q ^ word'.length := by
    dsimp [Q, δjet]
    rw [div_eq_mul_inv, ← inv_pow, inv_div]
    simp
  have hjetBound : ‖complexIndependentJet word' f x₀‖ ≤
      M₁ * (Real.rpow W Cw * Q ^ word'.length) := by
    calc
      _ ≤ (M₁ * Real.rpow W Cw) / δjet ^ word'.length := hcauchy
      _ = M₁ * Real.rpow W Cw * (1 / δjet ^ word'.length) := by ring
      _ = M₁ * (Real.rpow W Cw * Q ^ word'.length) := by rw [hrecip]; ring
  have hC₀W : 1 ≤ C₀ * W := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ C₀ * W := mul_le_mul hC₀ hW (by norm_num) (by positivity)
  have hdenOne : 1 ≤ (C₀ * W) ^ (m + 1) := one_le_pow₀ hC₀W
  have hrleOne : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one hradiusDen).2 hdenOne
  have hWpos : 0 < W := Real.exp_pos _
  have hWpowOne : 1 ≤ Real.rpow W Cw := by
    calc
      1 = Real.rpow 1 Cw := by simp
      _ ≤ Real.rpow W Cw := Real.rpow_le_rpow (by norm_num) hW hCw.le
  have hQone : 1 ≤ Q := by
    change 1 ≤ (N + 1) / r
    apply (le_div_iff₀ hr).2
    nlinarith [hNnonneg, hrleOne]
  have hQpowOne : 1 ≤ Q ^ word'.length := one_le_pow₀ hQone
  have hjetBoundOne : 1 ≤ M₁ * (Real.rpow W Cw * Q ^ word'.length) := by
    calc
      1 = 1 * 1 * 1 := by ring
      _ ≤ (M₁ * Real.rpow W Cw) * Q ^ word'.length :=
        mul_le_mul (mul_le_mul hM₁ hWpowOne (by norm_num) (by positivity))
          hQpowOne (by norm_num) (by positivity)
      _ = M₁ * (Real.rpow W Cw * Q ^ word'.length) := by ring
  have hmax : max 1 ‖complexIndependentJet word' f x₀‖ ≤
      M₁ * (Real.rpow W Cw * Q ^ word'.length) := max_le_iff.mpr ⟨hjetBoundOne, hjetBound⟩
  have hlogjet : logPlusNorm (complexIndependentJet word' f x₀) ≤
      Real.log M₁ + Cw * Real.log W + N * Real.log Q := by
    unfold logPlusNorm
    have hlog := Real.log_le_log (by positivity) hmax
    have hWpowPos : 0 < Real.rpow W Cw := Real.rpow_pos_of_pos hWpos Cw
    have hQpowPos : 0 < Q ^ word'.length := by positivity
    have hlogProduct : Real.log (M₁ * (Real.rpow W Cw * Q ^ word'.length)) =
        Real.log M₁ + Cw * Real.log W + N * Real.log Q := by
      have houter := Real.log_mul hM₁pos.ne' (mul_pos hWpowPos hQpowPos).ne'
      have hinner := Real.log_mul hWpowPos.ne' hQpowPos.ne'
      have hlogWpow : Real.log (Real.rpow W Cw) = Cw * Real.log W := by
        change Real.log (W ^ Cw) = Cw * Real.log W
        exact Real.log_rpow hWpos Cw
      calc
        Real.log (M₁ * (Real.rpow W Cw * Q ^ word'.length)) =
            Real.log M₁ + Real.log (Real.rpow W Cw * Q ^ word'.length) := houter
        _ = Real.log M₁ + (Real.log (Real.rpow W Cw) + Real.log (Q ^ word'.length)) := by
          rw [hinner]
        _ = Real.log M₁ + Cw * Real.log W + N * Real.log Q := by
          rw [hlogWpow, Real.log_pow]
          simp [N, add_assoc]
    exact hlog.trans_eq hlogProduct
  have hlogW : Real.log W = T''.path.referenceLog j z.re + 1 := by
    dsimp [W]
    rw [Real.log_exp]
  have hlogQ : Real.log Q = Real.log (N + 1) + ((m : ℝ) + 1) *
      (Real.log C₀ + T''.path.referenceLog j z.re + 1) := by
    dsimp [Q, r, W]
    rw [Real.log_div hN1.ne' hr.ne']
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul hC₀pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    simp only [Real.log_one]
    push_cast
    ring
  have hNlog : 0 ≤ Real.log (N + 1) := by
    apply Real.log_nonneg
    linarith
  have hNmaxlog : Real.log (N + 1) ≤ Real.log ((nmax : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hconst₁ : N * Real.log (N + 1) ≤
      (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
    mul_le_mul hNle hNmaxlog hNlog (by positivity)
  have hlogC₀ : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have hfactor₀ : 0 ≤ ((m : ℝ) + 1) * (Real.log C₀ + 1) :=
    mul_nonneg (by positivity) (by linarith)
  have hconst₂ : N * (((m : ℝ) + 1) * (Real.log C₀ + 1)) ≤
      (nmax : ℝ) * ((m : ℝ) + 1) * (Real.log C₀ + 1) :=
    calc
      N * (((m : ℝ) + 1) * (Real.log C₀ + 1)) ≤
          (nmax : ℝ) * (((m : ℝ) + 1) * (Real.log C₀ + 1)) :=
        mul_le_mul_of_nonneg_right hNle hfactor₀
      _ = (nmax : ℝ) * ((m : ℝ) + 1) * (Real.log C₀ + 1) := by ring
  have hNfactor : N * ((m : ℝ) + 1) ≤ (nmax : ℝ) * ((m : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hNle (by positivity)
  have hcoeffL : (N * ((m : ℝ) + 1) + Cw) * T''.path.referenceLog j z.re ≤
      ((nmax : ℝ) * ((m : ℝ) + 1) + Cw) * T''.path.referenceLog j z.re :=
    mul_le_mul_of_nonneg_right (by nlinarith [hNfactor]) hLnonneg
  have hsplit : Real.log M₁ + Cw * (T''.path.referenceLog j z.re + 1) +
      N * (Real.log (N + 1) + ((m : ℝ) + 1) *
        (Real.log C₀ + T''.path.referenceLog j z.re + 1)) =
      (Real.log M₁ + N * Real.log (N + 1) +
        N * ((m : ℝ) + 1) * (Real.log C₀ + 1) + Cw) +
        (N * ((m : ℝ) + 1) + Cw) * T''.path.referenceLog j z.re := by ring
  have hlogbound : logPlusNorm (complexIndependentJet word' f x₀) ≤
      Aa + cc * T''.path.referenceLog j z.re := by
    rw [hlogQ, hlogW] at hlogjet
    calc
      logPlusNorm (complexIndependentJet word' f x₀) ≤
          Real.log M₁ + Cw * (T''.path.referenceLog j z.re + 1) +
            N * (Real.log (N + 1) + ((m : ℝ) + 1) *
              (Real.log C₀ + T''.path.referenceLog j z.re + 1)) := hlogjet
      _ = (Real.log M₁ + N * Real.log (N + 1) +
          N * ((m : ℝ) + 1) * (Real.log C₀ + 1) + Cw) +
          (N * ((m : ℝ) + 1) + Cw) * T''.path.referenceLog j z.re := hsplit
      _ ≤ Aa + cc * T''.path.referenceLog j z.re := by
        dsimp [Aa, cc]
        have hconstant : Real.log M₁ + N * Real.log (N + 1) +
            N * ((m : ℝ) + 1) * (Real.log C₀ + 1) + Cw ≤
            Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
              (nmax : ℝ) * ((m : ℝ) + 1) * (Real.log C₀ + 1) + Cw := by
          calc
            _ = (Real.log M₁ + N * Real.log (N + 1)) +
                (N * ((m : ℝ) + 1) * (Real.log C₀ + 1) + Cw) := by ring
            _ ≤ (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1)) +
                ((nmax : ℝ) * ((m : ℝ) + 1) * (Real.log C₀ + 1) + Cw) := by
              have hfirst : Real.log M₁ + N * Real.log (N + 1) ≤
                  Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) := by
                calc
                  _ = N * Real.log (N + 1) + Real.log M₁ := by ring
                  _ ≤ (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) + Real.log M₁ :=
                    add_le_add hconst₁ le_rfl
                  _ = _ := by ring
              have hsecond : N * ((m : ℝ) + 1) * (Real.log C₀ + 1) + Cw ≤
                  (nmax : ℝ) * ((m : ℝ) + 1) * (Real.log C₀ + 1) + Cw := by
                have hconst₂' : N * ((m : ℝ) + 1) * (Real.log C₀ + 1) ≤
                    (nmax : ℝ) * ((m : ℝ) + 1) * (Real.log C₀ + 1) := by
                  calc
                    _ = N * (((m : ℝ) + 1) * (Real.log C₀ + 1)) := by ring
                    _ ≤ _ := hconst₂
                calc
                  _ = Cw + N * ((m : ℝ) + 1) * (Real.log C₀ + 1) := by ring
                  _ ≤ Cw + (nmax : ℝ) * ((m : ℝ) + 1) * (Real.log C₀ + 1) :=
                    add_le_add le_rfl hconst₂'
                  _ = _ := by ring
              exact add_le_add hfirst hsecond
            _ = _ := by ring
        exact add_le_add hconstant hcoeffL
  have hbuffer : Real.exp (T''.path.referenceLog j z.re) /
      (T.commonBound * Real.rpow (T''.path.referenceLog j z.re)
        (T''.geometry.sidePower + 1)) ≤
        ((T''.geometry.determination sign j).scale j z).re := by
    have hsum : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
        ((T''.geometry.determination sign j).scale l z).re := by
      apply Finset.sum_nonneg
      intro l hl
      have hjl : j < l := (Finset.mem_filter.mp hl).2
      have hret := T''.geometry.retained_buffer sign j l z (le_of_lt hjl) hzRoom
      have hposlog := T''.geometry.reference_positive sign j l z.re hzRoom.1
      have hpos : 0 < Real.exp (T''.path.referenceLog l z.re) /
          (1 + T''.path.referenceLog l z.re) ^ T''.geometry.bufferPower := by
        exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
      exact (lt_of_lt_of_le hpos hret).le
    have hpow : 0 < Real.rpow (T''.path.referenceLog j z.re)
        (T''.geometry.sidePower + 1) := Real.rpow_pos_of_pos (by linarith) _
    have hdenOld : 0 < T''.geometry.constant *
        Real.rpow (T''.path.referenceLog j z.re) (T''.geometry.sidePower + 1) :=
      mul_pos T''.geometry.constant_positive hpow
    have hdenLe := mul_le_mul_of_nonneg_right (T.geometry_bound i) hpow.le
    have hfrac : Real.exp (T''.path.referenceLog j z.re) /
        (T.commonBound * Real.rpow (T''.path.referenceLog j z.re)
          (T''.geometry.sidePower + 1)) ≤
        Real.exp (T''.path.referenceLog j z.re) /
          (T''.geometry.constant * Real.rpow (T''.path.referenceLog j z.re)
            (T''.geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hdenOld hdenLe
    have hinward := T''.geometry.inward_buffer sign j z hzRoom hz.2
    have hleft : 0 ≤ T''.geometry.sideWeight *
        ∑ l ∈ Finset.univ.filter (j < ·),
          ((T''.geometry.determination sign j).scale l z).re :=
      mul_nonneg T''.geometry.sideWeight_positive.le hsum
    have hinward' := hinward
    rw [FreePath.scale] at hinward'
    have hpartial : Real.exp (T''.path.referenceLog j z.re) /
        (T''.geometry.constant * Real.rpow (T''.path.referenceLog j z.re)
          (T''.geometry.sidePower + 1)) ≤
        ((T''.geometry.determination sign j).scale j z).re := by
      calc
        _ ≤ T''.geometry.sideWeight *
            ∑ l ∈ Finset.univ.filter (j < ·),
              ((T''.geometry.determination sign j).scale l z).re +
              Real.exp (T''.path.referenceLog j z.re) /
                (T''.geometry.constant * Real.rpow (T''.path.referenceLog j z.re)
                  (T''.geometry.sidePower + 1)) := le_add_of_nonneg_left hleft
        _ ≤ ((T''.geometry.determination sign j).scale j z).re := hinward'
    exact hfrac.trans hpartial
  have hlogAbs : Aa + cc * T''.path.referenceLog j z.re ≤ K₀ *
      (Real.exp (T''.path.referenceLog j z.re) /
        (T.commonBound * Real.rpow (T''.path.referenceLog j z.re)
          (T''.geometry.sidePower + 1))) :=
    habsorb (T''.path.referenceLog j z.re)
      (Real.exp (T''.path.referenceLog j z.re) /
        (T.commonBound * Real.rpow (T''.path.referenceLog j z.re)
          (T''.geometry.sidePower + 1))) T''.geometry.sidePower
      hLjready T''.geometry.sidePower_upper le_rfl
  have hfinal : logPlusNorm (((E' i).raw sign label).jet word' z) ≤
      K₀ * ((T''.geometry.determination sign j).scale j z).re := by
    rw [hjetId word']
    exact hlogbound.trans (hlogAbs.trans (mul_le_mul_of_nonneg_left hbuffer hK₀))
  simpa [T', T'', label] using hfinal

end Hilbert16.AdditiveA
