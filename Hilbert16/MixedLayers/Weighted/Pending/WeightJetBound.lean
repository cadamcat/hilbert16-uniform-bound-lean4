import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitSymbols.Jets
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.TransitionDefs
/-!
# Local form and jets of bin-weighted sums
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A)

private def weightJetSlotDirection {d : ℕ} (slot : ComplexDerivativeSlot d) :
    ComplexSpace d :=
  Pi.single slot.1 (if slot.2 then Complex.I else 1)

private theorem weightJet_fderiv_real_eq_complex_apply {d : ℕ}
    {g : ComplexSpace d → ℂ} {y v : ComplexSpace d}
    (hg : DifferentiableAt ℂ g y) :
    (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  have hrr : fderiv ℝ g y = (fderiv ℂ g y).restrictScalars ℝ :=
    hg.fderiv_restrictScalars ℝ
  rw [hrr]
  rfl

private theorem weightJet_fderiv_slice_deriv {d : ℕ} {g : ComplexSpace d → ℂ}
    {x v : ComplexSpace d} (hg : DifferentiableAt ℂ g x) :
    (fderiv ℝ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℂ (fun w : ℂ => x + w • v) 0 :=
    hline.differentiableAt
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]
    exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0)
    hg0 hline_diff
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  rw [weightJet_fderiv_real_eq_complex_apply hg]
  simpa only [Function.comp_def] using hcomp.symm

private theorem weightJet_complexIndependentJet_cons_slice {d : ℕ}
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {slot : ComplexDerivativeSlot d}
    {rest : List (ComplexDerivativeSlot d)}
    (hf : DifferentiableAt ℂ (complexIndependentJet rest f) x) :
    complexIndependentJet (slot :: rest) f x =
      deriv (fun w : ℂ => complexIndependentJet rest f
        (x + w • weightJetSlotDirection slot)) 0 := by
  obtain ⟨j, im⟩ := slot
  simp only [complexIndependentJet, weightJetSlotDirection]
  exact weightJet_fderiv_slice_deriv hf

private theorem weightJet_analyticOnNhd_complexIndependentJet {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (v : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet v f) U := by
  induction v with
  | nil => simpa only [complexIndependentJet] using hf
  | cons slot v ih =>
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (complexIndependentJet v f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U,
        (fderiv ℂ (complexIndependentJet v f) y) (weightJetSlotDirection slot) =
          complexIndependentJet (slot :: v) f y := by
      intro y hy
      obtain ⟨j, im⟩ := slot
      simp only [complexIndependentJet, weightJetSlotDirection]
      exact (weightJet_fderiv_real_eq_complex_apply (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (complexIndependentJet v f)) U :=
      AnalyticOnNhd.fderiv ih
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (complexIndependentJet v f) y)
          (weightJetSlotDirection slot)) U :=
      (ContinuousLinearMap.apply ℂ ℂ (weightJetSlotDirection slot)).comp_analyticOnNhd hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (complexIndependentJet v f) y)
          (weightJetSlotDirection slot))
        (complexIndependentJet (slot :: v) f) U := fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ
      (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

private theorem weightJet_norm_slot_direction {d : ℕ}
    (slot : ComplexDerivativeSlot d) : ‖weightJetSlotDirection slot‖ = 1 := by
  obtain ⟨j, im⟩ := slot
  simp only [weightJetSlotDirection, Pi.norm_single]
  by_cases h : im <;> simp [h, Complex.norm_I]

private theorem weightJet_complexIndependentJet_bound_of_ball {d : ℕ}
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {R M : ℝ}
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (v : List (ComplexDerivativeSlot d)) {δ : ℝ} (hδ : 0 < δ)
    {y : ComplexSpace d}
    (hy : y ∈ Metric.ball x (R - v.length * δ)) :
    ‖complexIndependentJet v f y‖ ≤ M / δ ^ v.length := by
  induction v generalizing y with
  | nil =>
    simp only [complexIndependentJet, List.length_nil, Nat.cast_zero, zero_mul,
      sub_zero, pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons slot v ih =>
    obtain ⟨j, im⟩ := slot
    have hlen : ((((j, im) :: v).length : ℕ) : ℝ) = (v.length : ℝ) + 1 := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hlen] at hy
    have hvn : ‖weightJetSlotDirection (j, im)‖ = 1 :=
      weightJet_norm_slot_direction (j, im)
    have hjetana : AnalyticOnNhd ℂ (complexIndependentJet v f)
        (Metric.ball x R) :=
      weightJet_analyticOnNhd_complexIndependentJet Metric.isOpen_ball hana v
    have hmem0 : dist y x < R - ((v.length : ℝ) + 1) * δ := Metric.mem_ball.mp hy
    have hnn : (0 : ℝ) ≤ ((v.length : ℝ) + 1) * δ :=
      mul_nonneg (by positivity) hδ.le
    have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (by linarith)
    have hdiffAtC : DifferentiableAt ℂ (complexIndependentJet v f) y :=
      (hjetana.differentiableOn).differentiableAt
        (Metric.isOpen_ball.mem_nhds hUmem)
    have hstep : complexIndependentJet ((j, im) :: v) f y =
        deriv (fun z : ℂ => complexIndependentJet v f
          (y + z • weightJetSlotDirection (j, im))) 0 :=
      weightJet_complexIndependentJet_cons_slice hdiffAtC
    rw [hstep]
    have hSana : AnalyticOnNhd ℂ
        (fun z : ℂ => complexIndependentJet v f
          (y + z • weightJetSlotDirection (j, im)))
        ((fun z : ℂ => y + z • weightJetSlotDirection (j, im))
          ⁻¹' (Metric.ball x R)) := by
      intro z hz
      have hline : AnalyticAt ℂ
          (fun u : ℂ => y + u • weightJetSlotDirection (j, im)) z :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hpt : y + z • weightJetSlotDirection (j, im) ∈ Metric.ball x R := hz
      have hcomp := AnalyticAt.comp (g := complexIndependentJet v f)
        (f := fun u : ℂ => y + u • weightJetSlotDirection (j, im)) (x := z)
        (hjetana _ hpt) hline
      simpa only [Function.comp_def] using hcomp
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun z : ℂ => y + z • weightJetSlotDirection (j, im))
          ⁻¹' (Metric.ball x R) := by
      intro z hz
      have hznorm : ‖z‖ ≤ δ := by
        have hmem := Metric.mem_closedBall.mp hz
        simpa [dist_eq_norm] using hmem
      have htri : dist (y + z • weightJetSlotDirection (j, im)) x ≤
          dist y x + ‖z‖ * ‖weightJetSlotDirection (j, im)‖ := by
        have heq : (y + z • weightJetSlotDirection (j, im)) - x =
            (y - x) + z • weightJetSlotDirection (j, im) := by abel
        calc
          dist (y + z • weightJetSlotDirection (j, im)) x
              = ‖(y + z • weightJetSlotDirection (j, im)) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + z • weightJetSlotDirection (j, im)‖ := by rw [heq]
          _ ≤ ‖y - x‖ + ‖z • weightJetSlotDirection (j, im)‖ := norm_add_le _ _
          _ = dist y x + ‖z‖ * ‖weightJetSlotDirection (j, im)‖ := by
            rw [dist_eq_norm, norm_smul]
      rw [hvn] at htri
      have hle : ‖z‖ * 1 ≤ δ * 1 := mul_le_mul_of_nonneg_right hznorm zero_le_one
      have hlδ : (0 : ℝ) ≤ (v.length : ℝ) * δ :=
        mul_nonneg (Nat.cast_nonneg _) hδ.le
      apply Metric.mem_ball.mpr
      linarith
    have hdiffU : DifferentiableOn ℂ
        (fun z : ℂ => complexIndependentJet v f
          (y + z • weightJetSlotDirection (j, im)))
        ((fun z : ℂ => y + z • weightJetSlotDirection (j, im))
          ⁻¹' (Metric.ball x R)) := hSana.differentiableOn
    have hdiffCl : DiffContOnCl ℂ
        (fun z : ℂ => complexIndependentJet v f
          (y + z • weightJetSlotDirection (j, im)))
        (Metric.ball (0 : ℂ) δ) := hdiffU.diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖complexIndependentJet v f
          (y + z • weightJetSlotDirection (j, im))‖ ≤ M / δ ^ v.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by
        have hmem := Metric.mem_sphere.mp hz
        simpa [dist_eq_norm] using hmem
      have hzmem : y + z • weightJetSlotDirection (j, im) ∈
          Metric.ball x (R - v.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • weightJetSlotDirection (j, im)) x ≤
            dist y x + ‖z‖ * ‖weightJetSlotDirection (j, im)‖ := by
          have heq : (y + z • weightJetSlotDirection (j, im)) - x =
              (y - x) + z • weightJetSlotDirection (j, im) := by abel
          calc
            dist (y + z • weightJetSlotDirection (j, im)) x
                = ‖(y + z • weightJetSlotDirection (j, im)) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • weightJetSlotDirection (j, im)‖ := by rw [heq]
            _ ≤ ‖y - x‖ + ‖z • weightJetSlotDirection (j, im)‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖weightJetSlotDirection (j, im)‖ := by
              rw [dist_eq_norm, norm_smul]
        rw [hvn, hznorm] at htri
        have heq : ((v.length : ℝ) + 1) * δ = (v.length : ℝ) * δ + δ := by ring
        linarith
      exact ih hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      hδ hdiffCl hsphere
    have hpow : (M / δ ^ v.length) / δ = M / δ ^ (v.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy

/- Proof sketch. On the ball, `binModulus x = exp (Re g x)`, so `X.weight p x = binBump (Re g x / Real.log 2 - p)`
(`Real.logb`, `Real.log_exp`). `g` is holomorphic on the ball with `‖g x - g x₀‖ ≤ 1`, so by Cauchy its complex derivatives
at `x₀` of order `i` are bounded by `i! r^{-i}` (`complexIndependentJet_bound_of_ball`, ExactZeroCharts/ComplexJetCauchy.lean,
applied to `g - g x₀`), and the real jets of `Re g` are real parts of those (each real slot derivative of a holomorphic
function is `1` or `I` times its complex derivative). `binBump` is smooth with compact support, so its derivatives are bounded
(as in `iteratedDeriv_binWeight_le`). Faà di Bruno for the composite (or induction on the word: each derivative of
`binBump^{(i)} (u x) · P(jets of u)` adds one factor `u'` or differentiates a jet of `u`) gives
`‖jet w‖ ≤ Cw r^{-|w|}` with `Cw` depending only on `|w|` (`r ≤ 1`). The constant is uniform in `p`: shifting by `p` only
translates the argument of `binBump`. -/
/-- Jets of a bin weight at a point where the bin modulus is `exp (Re g)` for a holomorphic `g` of oscillation `≤ 1` on a ball
of radius `r ≤ 1` are bounded by `Cw r^{-|w|}`, uniformly in the bin.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem weight_jet_bound (w : List (ComplexDerivativeSlot (n + k))) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (p : ℤ) (x₀ : ComplexSpace (n + k)) (r : ℝ) (g : ComplexSpace (n + k) → ℂ),
      0 < r → r ≤ 1 → AnalyticOnNhd ℂ g (Metric.ball x₀ r) →
      (∀ x ∈ Metric.ball x₀ r, binModulus X.extension X.binNode x = Real.exp (g x).re) →
      (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) →
      ‖complexIndependentJet w (fun x => (X.weight p x : ℂ)) x₀‖ ≤ Cw / r ^ w.length := by
  classical
  let d : ℕ := n + k
  let N : ℕ := w.length
  have hbumpSmooth : ContDiff ℝ (⊤ : ℕ∞) binBump := by
    unfold binBump
    exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_id.add contDiff_const) |>.sub
        (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))
  have hbumpBound (j : ℕ) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |iteratedDeriv j binBump t| ≤ M := by
    have hcont : Continuous (iteratedDeriv j binBump) :=
      hbumpSmooth.continuous_iteratedDeriv j (by simp)
    have hcontK : ContinuousOn (iteratedDeriv j binBump) (Set.Icc (-1 : ℝ) 1) :=
      hcont.continuousOn.mono (Set.subset_univ _)
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn hcontK
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro t
    by_cases hleft : t < -1
    · have hEq : Set.EqOn binBump (fun _ : ℝ => 0) (Set.Iio (-1)) := by
        intro y hy
        have hy' : y < -1 := Set.mem_Iio.mp hy
        unfold binBump
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith)]
        norm_num
      have hder := hEq.iteratedDeriv_of_isOpen isOpen_Iio j
      have hzero : iteratedDeriv j binBump t = 0 := by
        simpa using hder hleft
      rw [hzero]
      simp
    · by_cases hright : 1 < t
      · have hEq : Set.EqOn binBump (fun _ : ℝ => 0) (Set.Ioi 1) := by
          intro y hy
          have hy' : 1 < y := Set.mem_Ioi.mp hy
          unfold binBump
          rw [Real.smoothTransition.one_of_one_le (by linarith),
            Real.smoothTransition.one_of_one_le (by linarith)]
          norm_num
        have hder := hEq.iteratedDeriv_of_isOpen isOpen_Ioi j
        have hzero : iteratedDeriv j binBump t = 0 := by
          simpa using hder hright
        rw [hzero]
        simp
      · have ht : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_not_gt hleft, le_of_not_gt hright⟩
        have hnorm := hM t ht
        have habs : |iteratedDeriv j binBump t| ≤ M := by
          simpa [Real.norm_eq_abs] using hnorm
        exact habs.trans (le_max_left M 0)
  let BM : ℕ → ℝ := fun j => Classical.choose (hbumpBound j)
  have hBM_nonneg (j : ℕ) : 0 ≤ BM j := (Classical.choose_spec (hbumpBound j)).1
  have hBM_bound (j : ℕ) (t : ℝ) : |iteratedDeriv j binBump t| ≤ BM j :=
    (Classical.choose_spec (hbumpBound j)).2 t
  let Btot : ℝ := ∑ j ∈ Finset.range (N + 1), BM j
  have hBtot_nonneg : 0 ≤ Btot := by
    dsimp [Btot]
    exact Finset.sum_nonneg fun j hj => hBM_nonneg j
  have hBM_le (j : ℕ) (hj : j ≤ N) : BM j ≤ Btot := by
    dsimp [Btot]
    exact Finset.single_le_sum (fun q hq => hBM_nonneg q)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let L : ℂ →L[ℝ] ℝ := (Real.log 2)⁻¹ • Complex.reCLM
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hL_apply (z : ℂ) : L z = z.re / Real.log 2 := by
    simp [L, div_eq_mul_inv, mul_comm]
  let DL : ℝ := max 1 ‖L‖
  have hDL_ge_one : 1 ≤ DL := le_max_left _ _
  have hDL_ge_norm : ‖L‖ ≤ DL := le_max_right _ _
  have hLder (j : ℕ) (hj : 1 ≤ j) (z : ℂ) :
      ‖iteratedFDeriv ℝ j (fun y : ℂ => L y) z‖ ≤ DL ^ j := by
    cases j with
    | zero => omega
    | succ q =>
      by_cases hq : q = 0
      · subst q
        rw [norm_iteratedFDeriv_one]
        have hfd : fderiv ℝ (fun y : ℂ => L y) z = L := by
          simpa using L.isBoundedLinearMap.fderiv
        rw [hfd]
        simpa [pow_one] using hDL_ge_norm
      · have hrec := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := q)
          (f := fun y : ℂ => L y) (x := z)
        have hfd : fderiv ℝ (fun y : ℂ => L y) = fun _ => L := by
          funext y
          simpa using L.isBoundedLinearMap.fderiv
        have hzero : ‖iteratedFDeriv ℝ (q + 1) (fun y : ℂ => L y) z‖ = 0 := by
          rw [← hrec, hfd, iteratedFDeriv_const_of_ne hq]
          simp
        rw [hzero]
        positivity
  let Dreal : ℝ := max 1 ‖(Complex.ofRealCLM : ℝ →L[ℝ] ℂ)‖
  have hDreal_ge : ‖(Complex.ofRealCLM : ℝ →L[ℝ] ℂ)‖ ≤ Dreal := le_max_right _ _
  let Cphi : ℝ := Dreal * ((N.factorial : ℝ) * Btot * DL ^ N)
  have hCphi_nonneg : 0 ≤ Cphi := by
    dsimp [Cphi]
    positivity
  let A₀ : ℝ := max 1 (2 * (d : ℝ) * ((N : ℝ) + 2))
  let Cw : ℝ := (N.factorial : ℝ) * Cphi * A₀ ^ N
  have hCw_nonneg : 0 ≤ Cw := by
    dsimp [Cw]
    positivity
  refine ⟨Cw, hCw_nonneg, ?_⟩
  intro p x₀ r g hr hrle hana hmod hosc
  let c : ℝ := (g x₀).re / Real.log 2 - (p : ℝ)
  let ψ : ℝ → ℝ := fun t => binBump (t + c)
  let Φ : ℂ → ℂ := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ (fun z : ℂ => ψ (L z))
  let h : ComplexSpace d → ℂ := fun x => g x - g x₀
  let U : Set (ComplexSpace d) := Metric.ball x₀ r
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := Metric.mem_ball_self hr
  have hψSmooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    apply hbumpSmooth.comp
    simpa [ψ] using (contDiff_id.add contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => t + c)
  have hΦSmooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    have hreal : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => ψ (L z)) := hψSmooth.comp L.contDiff
    simpa [Φ] using ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.comp hreal)
  have hψder (j : ℕ) (hj : j ≤ N) (t : ℝ) :
      ‖iteratedFDeriv ℝ j ψ t‖ ≤ Btot := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hshift : iteratedDeriv j ψ t = iteratedDeriv j binBump (t + c) := by
      simpa [ψ] using congrFun (iteratedDeriv_comp_add_const j binBump c) t
    rw [hshift]
    exact (hBM_bound j (t + c)).trans (hBM_le j hj)
  have hΦrealBound (j : ℕ) (hj : j ≤ N) :
      ‖iteratedFDeriv ℝ j (fun z : ℂ => ψ (L z)) 0‖ ≤
        (j.factorial : ℝ) * Btot * DL ^ j := by
    apply norm_iteratedFDeriv_comp_le (g := ψ) (f := fun z : ℂ => L z)
      (n := j) hψSmooth L.contDiff (by simp) (0 : ℂ)
      (C := Btot) (D := DL)
    · intro i hi
      exact hψder i (le_trans hi hj) (L 0)
    · intro i hi₁ hi
      exact hLder i hi₁ 0
  have hΦder (j : ℕ) (hj : j ≤ N) : ‖iteratedFDeriv ℝ j Φ 0‖ ≤ Cphi := by
    have horder : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (show (j : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)
    have hpost : ‖iteratedFDeriv ℝ j Φ 0‖ ≤
        ‖(Complex.ofRealCLM : ℝ →L[ℝ] ℂ)‖ *
          ‖iteratedFDeriv ℝ j (fun z : ℂ => ψ (L z)) 0‖ := by
      change ‖iteratedFDeriv ℝ j
        ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ (fun z : ℂ => ψ (L z))) 0‖ ≤ _
      exact (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).norm_iteratedFDeriv_comp_left
        (hψSmooth.comp L.contDiff).contDiffAt horder
    have hfac : (j.factorial : ℝ) ≤ (N.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hj
    have hpow : DL ^ j ≤ DL ^ N := by
      gcongr
    calc
      ‖iteratedFDeriv ℝ j Φ 0‖
          ≤ ‖(Complex.ofRealCLM : ℝ →L[ℝ] ℂ)‖ *
              ‖iteratedFDeriv ℝ j (fun z : ℂ => ψ (L z)) 0‖ := by
            simpa [Φ] using hpost
      _ ≤ Dreal * ((j.factorial : ℝ) * Btot * DL ^ j) := by
            gcongr
            exact hΦrealBound j hj
      _ ≤ Cphi := by
            dsimp [Cphi]
            gcongr
  have hAnalytic : AnalyticOnNhd ℂ h U := by
    dsimp [h, U]
    exact hana.sub analyticOnNhd_const
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) h U :=
    (hAnalytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  let δ : ℝ := r / ((N : ℝ) + 2)
  have hδpos : 0 < δ := div_pos hr (by positivity)
  have hinner (j : ℕ) (hj : j ≤ N) :
      ‖iteratedFDeriv ℝ j h x₀‖ ≤
        (2 * (d : ℝ) * ((N : ℝ) + 2) / r) ^ j := by
    have hdir : ∀ v : List (ComplexDerivativeSlot d), v.length = j →
        ‖complexIndependentJet v h x₀‖ ≤ (((N : ℝ) + 2) / r) ^ j := by
      intro v hv
      have hvle : v.length ≤ N := by rw [hv]; exact hj
      have hlen : (v.length : ℝ) < (N : ℝ) + 2 := by
        have hnat : v.length < N + 1 := Nat.lt_succ_of_le hvle
        exact_mod_cast (lt_trans hnat (by omega))
      have hden : 0 < (N : ℝ) + 2 := by positivity
      have hquot : (v.length : ℝ) / ((N : ℝ) + 2) < 1 := (div_lt_one hden).2 hlen
      have hprod : (v.length : ℝ) * δ < r := by
        calc
          (v.length : ℝ) * δ = ((v.length : ℝ) / ((N : ℝ) + 2)) * r := by
            dsimp [δ]
            ring
          _ < 1 * r := mul_lt_mul_of_pos_right hquot hr
          _ = r := one_mul r
      have hrad : 0 < r - (v.length : ℝ) * δ := by linarith
      have hy : x₀ ∈ Metric.ball x₀ (r - (v.length : ℝ) * δ) := by
        rw [Metric.mem_ball, dist_self]
        exact hrad
      have hcauchy := weightJet_complexIndependentJet_bound_of_ball
        (f := h) (hana := hAnalytic)
        (hbnd := fun y hy => hosc y hy) v hδpos (y := x₀) hy
      have hden_ne : ((N : ℝ) + 2) ≠ 0 := by positivity
      have hpow : 1 / δ ^ j = (((N : ℝ) + 2) / r) ^ j := by
        calc
          1 / δ ^ j = 1 / (r ^ j / ((N : ℝ) + 2) ^ j) := by
            rw [show δ = r / ((N : ℝ) + 2) by rfl, div_pow]
          _ = ((N : ℝ) + 2) ^ j / r ^ j := by
            field_simp [hr.ne', hden_ne]
          _ = (((N : ℝ) + 2) / r) ^ j := by rw [div_pow]
      calc
        ‖complexIndependentJet v h x₀‖ ≤ 1 / δ ^ v.length := by simpa using hcauchy
        _ = (((N : ℝ) + 2) / r) ^ j := by rw [hv, hpow]
    have hderiv := Hilbert16.ImplicitSymbols.iteratedFDeriv_of_directional_scalar
      (g := h) j ((((N : ℝ) + 2) / r) ^ j) Metric.isOpen_ball hx₀U hSmooth hdir
    calc
      ‖iteratedFDeriv ℝ j h x₀‖
          ≤ (2 * (d : ℝ)) ^ j * (((N : ℝ) + 2) / r) ^ j := hderiv
      _ = (2 * (d : ℝ) * (((N : ℝ) + 2) / r)) ^ j := by rw [← mul_pow]
      _ = (2 * (d : ℝ) * ((N : ℝ) + 2) / r) ^ j := by congr 1 <;> ring
  let A₀ : ℝ := max 1 (2 * (d : ℝ) * ((N : ℝ) + 2))
  let Dg : ℝ := A₀ / r
  have hA₀_ge_one : 1 ≤ A₀ := le_max_left _ _
  have hDg_ge_one : 1 ≤ Dg := by
    dsimp [Dg]
    exact (le_div_iff₀ hr).2 (by nlinarith [hA₀_ge_one])
  have hinner' (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ N) :
      ‖iteratedFDeriv ℝ j h x₀‖ ≤ Dg ^ j := by
    have hbase : 2 * (d : ℝ) * ((N : ℝ) + 2) / r ≤ Dg := by
      dsimp [Dg, A₀]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hr.le
    calc
      ‖iteratedFDeriv ℝ j h x₀‖ ≤
          (2 * (d : ℝ) * ((N : ℝ) + 2) / r) ^ j := hinner j hj
      _ ≤ Dg ^ j := by gcongr
  have hcomp : ‖iteratedFDeriv ℝ N (Φ ∘ h) x₀‖ ≤
      (N.factorial : ℝ) * Cphi * Dg ^ N := by
    have hcomp' := norm_iteratedFDerivWithin_comp_le
      (𝕜 := ℝ) (g := Φ) (f := h) (n := N) (s := U) (t := Set.univ)
      (x := x₀) hΦSmooth.contDiffOn hSmooth (by simp)
      uniqueDiffOn_univ hUopen.uniqueDiffOn (by simp) hx₀U
      (C := Cphi) (D := Dg)
      (by
        intro j hj
        rw [iteratedFDerivWithin_univ]
        have hx₀ : h x₀ = 0 := by simp [h]
        rw [hx₀]
        exact hΦder j hj)
      (by
        intro j hj₁ hj
        rw [iteratedFDerivWithin_of_isOpen j hUopen hx₀U]
        exact hinner' j hj₁ hj)
    have hglobal : ‖iteratedFDeriv ℝ N (Φ ∘ h) x₀‖ =
        ‖iteratedFDerivWithin ℝ N (Φ ∘ h) U x₀‖ := by
      rw [iteratedFDerivWithin_of_isOpen N hUopen hx₀U]
    rw [hglobal]
    exact hcomp'
  have hcompSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (Φ ∘ h) U :=
    hΦSmooth.comp_contDiffOn hSmooth
  have hjetle := Hilbert16.ImplicitSymbols.directional_of_iteratedFDeriv
    (Φ ∘ h) w hcompSmooth hUopen hx₀U
  have hmodlog (y : ComplexSpace d) (hy : y ∈ U) :
      Real.logb 2 (Real.exp (g y).re) = (g y).re / Real.log 2 := by
    change Real.log (Real.exp (g y).re) / Real.log 2 = _
    rw [Real.log_exp]
  have harg (y : ComplexSpace d) : L (h y) + c = (g y).re / Real.log 2 - (p : ℝ) := by
    rw [hL_apply]
    simp [h, c, Complex.sub_re]
    ring
  have hlocal : Set.EqOn (fun y => (X.weight p y : ℂ)) (Φ ∘ h) U := by
    intro y hy
    change (binBump (Real.logb 2 (binModulus X.extension X.binNode y) - (p : ℝ)) : ℂ) =
      (binBump (L (h y) + c) : ℂ)
    rw [hmod y hy, hmodlog y hy, harg y]
  have hjetEqOn : ∀ v : List (ComplexDerivativeSlot d),
      Set.EqOn (complexIndependentJet v (fun y => (X.weight p y : ℂ)))
        (complexIndependentJet v (Φ ∘ h)) U := by
    intro v
    induction v with
    | nil => exact hlocal
    | cons s v ih =>
        intro y hy
        simp only [complexIndependentJet]
        rw [(ih.eventuallyEq_of_mem (hUopen.mem_nhds hy)).fderiv_eq]
  have hjet : complexIndependentJet w (fun y => (X.weight p y : ℂ)) x₀ =
      complexIndependentJet w (Φ ∘ h) x₀ := hjetEqOn w hx₀U
  rw [hjet]
  calc
    ‖complexIndependentJet w (Φ ∘ h) x₀‖
        ≤ ‖iteratedFDeriv ℝ N (Φ ∘ h) x₀‖ := hjetle
    _ ≤ (N.factorial : ℝ) * Cphi * Dg ^ N := hcomp
    _ = Cw / r ^ N := by
      dsimp [Cw, Dg]
      rw [div_pow]
      field_simp [hr.ne']
      ring
    _ = Cw / r ^ w.length := by simp [N]


end MixedWeightedChart

end Hilbert16.MixedLayers
