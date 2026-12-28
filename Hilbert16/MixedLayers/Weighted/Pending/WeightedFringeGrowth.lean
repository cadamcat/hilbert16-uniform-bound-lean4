import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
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
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.ImplicitSymbols.Jets
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.CentralJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.ControlledBackgroundDrift
import Hilbert16.MixedLayers.Weighted.Pending.FinalJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueSmooth
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

private theorem weightedFringe_abs_im_realTaylor_le (N : ℕ) (reference : ℝ → ℂ)
    (u v M : ℝ) (hv : |v| ≤ 1) (href : (reference u).im = 0)
    (hjet : ∀ a, a ≤ N → ‖realJet a reference u‖ ≤ M) :
    |(realTaylor N reference u v).im| ≤ 2 * M * |v| := by
  let term : ℕ → ℂ := fun h =>
    (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u
  let tail : Finset ℕ := (Finset.range (N + 1)).filter (fun h => 1 ≤ h)
  have hsplit : realTaylor N reference u v = reference u + ∑ h ∈ tail, term h := by
    unfold realTaylor
    have hfilters := Finset.sum_filter_add_sum_filter_not
      (Finset.range (N + 1)) (fun h => 1 ≤ h) term
    have hzero :
        (∑ h ∈ (Finset.range (N + 1)).filter (fun h => ¬ 1 ≤ h), term h) = term 0 := by
      rw [Finset.sum_eq_single 0]
      · intro h hh hne
        have hnot := (Finset.mem_filter.mp hh).2
        exact (hne (by omega)).elim
      · intro h0
        exact False.elim (h0 (by simp))
    have hterm0 : term 0 = reference u := by simp [term, realJet]
    rw [← hfilters, hzero, hterm0]
    exact add_comm _ _
  have hcoeffsum :
      (∑ h ∈ tail, (1 / (h.factorial : ℝ))) ≤ 2 := by
    simpa [tail] using
      (Complex.sum_div_factorial_le (α := ℝ) 1 (N + 1) (by omega))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hjet 0 (Nat.zero_le _))
  have hterm_bound : ∀ h ∈ tail,
      ‖term h‖ ≤ (M * |v|) * (1 / (h.factorial : ℝ)) := by
    intro h hh
    have hhmem := Finset.mem_filter.mp hh
    have hlarge : 1 ≤ h := hhmem.2
    have hsmall : h ≤ N := by
      have := Finset.mem_range.mp hhmem.1
      omega
    have hpow : |v| ^ h ≤ |v| := by
      rw [show h = (h - 1) + 1 by omega, pow_succ]
      calc
        |v| ^ (h - 1) * |v| ≤ 1 * |v| :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg v) hv) (abs_nonneg v)
        _ = |v| := one_mul _
    have hfact : (0 : ℝ) < (h.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos h
    have hjet' := hjet h (by omega)
    have hnorm : ‖term h‖ =
        (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ := by
      simp [term, Complex.norm_I]
    rw [hnorm]
    calc
      (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ ≤
          (|v| / (h.factorial : ℝ)) * M := by
        exact mul_le_mul
          (div_le_div_of_nonneg_right hpow (by positivity)) hjet'
          (norm_nonneg _) (div_nonneg (abs_nonneg _) (le_of_lt hfact))
      _ = (M * |v|) * (1 / (h.factorial : ℝ)) := by ring
  have htailsum : (∑ h ∈ tail, ‖term h‖) ≤ 2 * M * |v| := by
    calc
      (∑ h ∈ tail, ‖term h‖) ≤
          ∑ h ∈ tail, (M * |v|) * (1 / (h.factorial : ℝ)) :=
        Finset.sum_le_sum (fun h hh => hterm_bound h hh)
      _ = (M * |v|) * ∑ h ∈ tail, (1 / (h.factorial : ℝ)) := by
        rw [Finset.mul_sum]
      _ ≤ (M * |v|) * 2 :=
        mul_le_mul_of_nonneg_left hcoeffsum (mul_nonneg hM (abs_nonneg _))
      _ = 2 * M * |v| := by ring
  calc
    |(realTaylor N reference u v).im| = |(∑ h ∈ tail, term h).im| := by
      rw [hsplit]
      simp only [Complex.add_im, href, zero_add]
    _ ≤ ‖∑ h ∈ tail, term h‖ := Complex.abs_im_le_norm _
    _ ≤ ∑ h ∈ tail, ‖term h‖ := norm_sum_le _ _
    _ ≤ 2 * M * |v| := htailsum

private theorem weightedFringe_background_imaginary_slope
    {ι : Type} {R : PacketRequest m n k b} (T : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (band : Fin m) (z : ℂ)
    (room : z ∈ ((T.test i).geometry.room sign band).domain)
    (height : |z.im| ≤ 1) (l : Fin m) :
    |(((T.test i).geometry.determination sign band).background z l).im| ≤
      3 * T.commonBound * |z.im| := by
  let B := T.backgroundControl i sign band l
  let root : Fin m := ⟨0, by have h := band.isLt; omega⟩
  have hroot := (T.test i).geometry.root_ray root rfl sign z.re (by
    simpa only [(T.test i).geometry.common_start] using room.1)
  have hrootdomain := T.background_domain i sign root l ⟨hroot, (T.test i).cut_le_re_of_mem_room hroot⟩
  have hreference : B.reference = (T.backgroundControl i sign root l).reference := by
    funext u
    rw [T.background_reference i sign band l u, T.background_reference i sign root l u]
  have hjet : ∀ a, a ≤ R.taylorOrder → ‖realJet a B.reference z.re‖ ≤ T.commonBound := by
    intro a ha
    rw [hreference]
    exact ((T.backgroundControl i sign root l).real_jet_bound a (by omega) z.re
      ⟨0, by simpa using hrootdomain⟩).trans (T.background_bound i sign root l)
  have href : (B.reference z.re).im = 0 := by
    rw [T.background_reference i sign band l z.re]
    simp
  have hzsplit : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have hBdomain : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ B.domain := by
    rw [hzsplit]
    exact T.background_domain i sign band l ⟨room, (T.test i).cut_le_re_of_mem_room room⟩
  have hcomparison := B.comparison 0 (Nat.zero_le _) z.re z.im hBdomain
  have herror : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      B.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero, hzsplit] using
      hcomparison
  have hpower : |z.im| ^ (R.taylorOrder + 1) ≤ |z.im| := by
    calc
      |z.im| ^ (R.taylorOrder + 1) = |z.im| ^ R.taylorOrder * |z.im| := by
        rw [pow_succ]
      _ ≤ 1 * |z.im| :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg z.im) height) (abs_nonneg _)
      _ = |z.im| := one_mul _
  have herror' : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      T.commonBound * |z.im| := by
    exact herror.trans ((mul_le_mul_of_nonneg_left hpower B.constant_positive.le).trans
      (mul_le_mul_of_nonneg_right (T.background_bound i sign band l) (abs_nonneg _)))
  have htaylor := weightedFringe_abs_im_realTaylor_le R.taylorOrder B.reference
    z.re z.im T.commonBound height href hjet
  have hval := T.background_value i sign band l
  have him : (B.value z).im =
      (B.value z - realTaylor R.taylorOrder B.reference z.re z.im).im +
        (realTaylor R.taylorOrder B.reference z.re z.im).im := by
    simp
  have hmain : |(B.value z).im| ≤ 3 * T.commonBound * |z.im| := by
    calc
      |(B.value z).im| ≤
        |(B.value z - realTaylor R.taylorOrder B.reference z.re z.im).im| +
          |(realTaylor R.taylorOrder B.reference z.re z.im).im| := by
        rw [him]
        exact abs_add_le _ _
      _ ≤ ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ +
          |(realTaylor R.taylorOrder B.reference z.re z.im).im| :=
        add_le_add (Complex.abs_im_le_norm _) le_rfl
      _ ≤ T.commonBound * |z.im| + 2 * T.commonBound * |z.im| :=
        add_le_add herror' htaylor
      _ = 3 * T.commonBound * |z.im| := by ring
  calc
    |(((T.test i).geometry.determination sign band).background z l).im| =
        |(B.value z).im| := by rw [hval room]
    _ ≤ 3 * T.commonBound * |z.im| := hmain

private theorem weightedFringe_deriv_ofReal_comp (f : ℝ → ℝ) :
    deriv (fun t => (f t : ℂ)) = fun t => ((deriv f t : ℝ) : ℂ) := by
  funext t
  by_cases hd : DifferentiableAt ℝ f t
  · exact hd.hasDerivAt.ofReal_comp.deriv
  · have hc : ¬ DifferentiableAt ℝ (fun t => (f t : ℂ)) t := by
      intro hc
      apply hd
      have h := (Complex.reCLM.differentiableAt).comp t hc
      simpa [Function.comp_def] using h
    rw [deriv_zero_of_not_differentiableAt hc, deriv_zero_of_not_differentiableAt hd]
    simp

private theorem weightedFringe_analyticOnNhd_flagScales (E : FlagChartExtension D) (l : Fin m) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => flagScales E x l)
      {x | complexOrdinaryPart x ∈ E.domain} := by
  let U : Set (ComplexSpace (n + k)) := {x | complexOrdinaryPart x ∈ E.domain}
  let iter (d : ℕ) (x : ComplexSpace (n + k)) : Fin m → ℂ :=
    (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x))^[d] 0
  have hi : ∀ d i, AnalyticOnNhd ℂ (fun x => iter d x i) U := by
    intro d
    induction d with
    | zero =>
        intro i
        simp only [iter, Function.iterate_zero, id_eq]
        exact analyticOnNhd_const
    | succ d ih =>
        intro i
        simp only [iter, Function.iterate_succ_apply']
        change AnalyticOnNhd ℂ
          (fun x => flagScaleStep F (E.background (complexOrdinaryPart x))
            (complexFreePart x) (iter d x) i) U
        by_cases hfree : i ∈ Set.range F.freeNode
        · obtain ⟨s, hs⟩ := Set.mem_range.mp hfree
          have hchoose : Classical.choose (Set.mem_range.mp hfree) = s := by
            apply F.freeNode.injective
            exact (Classical.choose_spec (Set.mem_range.mp hfree)).trans hs.symm
          have heq : (fun x => flagScaleStep F (E.background (complexOrdinaryPart x))
              (complexFreePart x) (iter d x) i) = fun x => complexFreePart x s := by
            funext x
            simp [flagScaleStep, hfree, hchoose]
          rw [heq]
          intro x hx
          exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
            (Fin.natAdd n s)).analyticAt x
        · have hsum : AnalyticOnNhd ℂ
              (fun x => ∑ j : Fin m, (F.coefficient i j : ℂ) * iter d x j) U := by
            simpa only [Finset.sum_fn] using
              Finset.analyticOnNhd_sum (Finset.univ : Finset (Fin m))
                (fun j hj => analyticOnNhd_const.mul (ih j))
          have hbg : AnalyticOnNhd ℂ
              (fun x => E.background (complexOrdinaryPart x) i) U := by
            exact analyticOnNhd_comp_complexOrdinaryPart (E.background_analytic i)
          have harg : AnalyticOnNhd ℂ
              (fun x => (∑ j : Fin m, (F.coefficient i j : ℂ) * iter d x j) +
                E.background (complexOrdinaryPart x) i) U := hsum.add hbg
          have heq : (fun x => flagScaleStep F (E.background (complexOrdinaryPart x))
              (complexFreePart x) (iter d x) i) = fun x => Complex.exp
                ((∑ j : Fin m, (F.coefficient i j : ℂ) * iter d x j) +
                  E.background (complexOrdinaryPart x) i) := by
            funext x
            simp [flagScaleStep, hfree]
          rw [heq]
          exact harg.cexp
  simpa [U, iter, flagScales, flagScaleVector] using hi m l

private theorem weightedFringe_flagScaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (Y : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B Y)^[d + 1] 0 i = (flagScaleStep F B Y)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let step := flagScaleStep F B Y
      have hleft : (step^[d + 1 + 1] 0) i = step (step^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' step (d + 1) 0) i
      have hright : (step^[d + 1] 0) i = step (step^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' step d 0) i
      rw [hleft, hright]
      change flagScaleStep F B Y (step^[d + 1] 0) i = flagScaleStep F B Y (step^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hz := F.triangular i j hji
          simp [hz]
        · have hij : i < j := lt_of_not_ge hji
          have hval : i.val < j.val := by simpa only [Fin.lt_def] using hij
          exact congrArg _ (ih j (by omega))

private theorem weightedFringe_flagScaleVector_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (Y : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B Y i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B Y j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B Y)^[m + 1] 0 j = (flagScaleStep F B Y)^[m] 0 j := by
    intro j
    exact weightedFringe_flagScaleStep_iterate_stable F B Y m j (by omega)
  have hfixed : flagScaleStep F B Y (flagScaleVector F B Y) = flagScaleVector F B Y := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm

private theorem weightedFringe_background_lipschitz (X : MixedWeightedChart word A)
    (l : Fin m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ComplexSpace n,
      u ∈ Metric.ball (fun j => (b j : ℂ)) (2 * X.radius) →
      v ∈ Metric.ball (fun j => (b j : ℂ)) (2 * X.radius) →
      ‖X.baseExtension.background u l - X.baseExtension.background v l‖ ≤ L * ‖u - v‖ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let radius := X.radius
  let f : ComplexSpace n → ℂ := fun w => X.baseExtension.background w l
  have hball4 : Metric.ball center (4 * radius) ⊆ X.baseExtension.domain := by
    intro w hw
    have hw' : w ∈ Metric.ball (fun j => (b j : ℂ)) (4 * X.radius) := by
      have hdist := Metric.mem_ball.mp hw
      change dist w (complexify b) < 4 * X.radius at hdist
      apply Metric.mem_ball.mpr
      change dist w (complexify b) < 4 * X.radius
      exact hdist
    have hdata : w ∈ X.baseData.ordinaryDomain := by
      exact X.ball_inside hw'
    exact hdata.1.1.1
  have hana : AnalyticOnNhd ℂ f (Metric.ball center (4 * radius)) := by
    exact (X.baseExtension.background_analytic l).mono hball4
  have hclosed3 : Metric.closedBall center (3 * radius) ⊆ Metric.ball center (4 * radius) := by
    intro w hw
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_closedBall.mp hw
    have hr : 0 < radius := X.radius_pos
    simpa [dist_eq_norm] using lt_of_le_of_lt hdist (by nlinarith)
  have hcompact : IsCompact (Metric.closedBall center (3 * radius)) :=
    isCompact_closedBall center (3 * radius)
  have hfd := hana.fderiv
  have hfdCont : ContinuousOn (fun w => fderiv ℂ f w) (Metric.closedBall center (3 * radius)) :=
    hfd.continuousOn.mono hclosed3
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hfdCont
  let L := max B 0
  have hL : 0 ≤ L := le_max_right _ _
  have hclosed2 : Metric.ball center (2 * radius) ⊆ Metric.closedBall center (3 * radius) := by
    intro w hw
    apply Metric.mem_closedBall.mpr
    have hd := Metric.mem_ball.mp hw
    simpa [dist_eq_norm] using le_trans hd.le (by nlinarith [X.radius_pos])
  have hfdBound : ∀ w ∈ Metric.ball center (2 * radius), ‖fderiv ℂ f w‖ ≤ L := by
    intro w hw
    exact (hB w (hclosed2 hw)).trans (le_max_left _ _)
  have hrestrictBound : ∀ w ∈ Metric.ball center (2 * radius),
      ‖fderiv ℝ f w‖ ≤ L := by
    intro w hw
    have hw4 : w ∈ Metric.ball center (4 * radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hw
    have hA := (hana w hw4).differentiableAt
    rw [hA.fderiv_restrictScalars ℝ]
    refine ContinuousLinearMap.opNorm_le_bound _ hL fun q => ?_
    calc
      ‖(fderiv ℂ f w).restrictScalars ℝ q‖ = ‖(fderiv ℂ f w) q‖ := rfl
      _ ≤ ‖fderiv ℂ f w‖ * ‖q‖ := (fderiv ℂ f w).le_opNorm q
      _ ≤ L * ‖q‖ := mul_le_mul_of_nonneg_right (hfdBound w hw) (norm_nonneg _)
  have hdiff : ∀ w ∈ Metric.ball center (2 * radius), DifferentiableAt ℝ f w := by
    intro w hw
    have hw4 : w ∈ Metric.ball center (4 * radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hw
    exact (hana w hw4).differentiableAt.restrictScalars ℝ
  have hconv : Convex ℝ (Metric.ball center (2 * radius)) := convex_ball _ _
  refine ⟨L, hL, ?_⟩
  intro u v hu hv
  have hu' : u ∈ Metric.ball center (2 * radius) := by simpa [center, radius] using hu
  have hv' : v ∈ Metric.ball center (2 * radius) := by simpa [center, radius] using hv
  exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hrestrictBound hv' hu'

private theorem weightedFringe_fringe_scale_bounds (X : MixedWeightedChart word A)
    (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hfringe : z ∈ ((T.test i).geometry.room sign j).fringe)
    (hside : 2 + X.extraWeight ≤ (X.plan array R').working.minimumSideWeight)
    {Mctrl : ℝ} {pwctrl : ℕ} {εctrl : VanishingModulus}
    (hctrl : ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos)
      X.boxRoom Mctrl pwctrl εctrl (T.test i))
    (herr : (T.test i).geometry.error.value z.re ≤ 1)
    (hgap : ∀ l : Fin m, j < l →
      0 ≤ (T.test i).path.referenceLog j z.re - (T.test i).path.referenceLog l z.re) :
    ∃ W s : ℝ,
      1 ≤ W ∧ 0 ≤ s ∧
      W = Real.exp ((T.test i).path.referenceLog j z.re + 1) ∧
      s = (((T.test i).geometry.determination sign j).scale j z).re ∧
      (∀ l, j ≤ l → ‖flagScales X.baseExtension ((T.test i).input z) l‖ ≤ W) ∧
      (∀ l, j ≤ l → |(flagScales X.baseExtension ((T.test i).input z) l).re| ≤ s) ∧
      Real.exp ((T.test i).path.referenceLog j z.re) /
        (T.commonBound * Real.rpow ((T.test i).path.referenceLog j z.re)
          ((T.test i).geometry.sidePower + 1)) ≤ s := by
  let Ti := T.test i
  let L := Ti.path.referenceLog j z.re
  let x₀ := Ti.input z
  let W := Real.exp (L + 1)
  let s := ((Ti.geometry.determination sign j).scale j z).re
  have hroom : z ∈ (Ti.geometry.room sign j).domain := hz
  have hL : 1 < L := Ti.geometry.reference_positive sign j j z.re hz.1
  have hW : 1 ≤ W := by
    dsimp [W]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hbg : ∀ l : Fin m,
      (Ti.geometry.determination sign j).background z l =
        X.baseExtension.background (Ti.ordinary.value z) l := by
    intro l
    simpa [FlagChartExtension.restrict] using hctrl.2.1 sign j z hz l
  have hscales : ∀ l : Fin m,
      flagScales X.baseExtension x₀ l = (Ti.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale X.baseExtension Ti hz hbg l
  have herr' : Ti.geometry.error.value z.re ≤ 1 := by simpa [Ti] using herr
  have hnorm : ∀ l : Fin m, j ≤ l →
      ‖flagScales X.baseExtension x₀ l‖ ≤ W := by
    intro l hjl
    have hangular := Ti.geometry.angular_real sign j l z hjl hz
    have hlogOrder : Ti.path.referenceLog l z.re ≤ L := by
      by_cases hlt : j < l
      · exact sub_nonneg.mp (hgap l hlt)
      · have hle : l ≤ j := le_of_not_gt hlt
        have heq : l = j := Fin.le_antisymm hle hjl
        subst l
        rfl
    rw [hscales l, BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hup := (abs_le.mp hangular).2
    dsimp [L] at hlogOrder ⊢
    linarith [herr']
  have hretained_pos : ∀ l : Fin m, j ≤ l → 0 <
      ((Ti.geometry.determination sign j).scale l z).re := by
    intro l hjl
    refine lt_of_lt_of_le ?_ (Ti.geometry.retained_buffer sign j l z hjl hz)
    exact div_pos (Real.exp_pos _)
      (pow_pos (by linarith [Ti.geometry.reference_positive sign j l z.re hz.1]) _)
  have hs : 0 < s := by
    dsimp [s]
    exact hretained_pos j le_rfl
  have hreal : ∀ l : Fin m, j ≤ l →
      |(flagScales X.baseExtension x₀ l).re| ≤ s := by
    intro l hjl
    rw [hscales l]
    by_cases heq : l = j
    · subst l
      change |s| ≤ s
      exact le_of_eq (abs_of_pos hs)
    · have hlt : j < l := lt_of_le_of_ne hjl (Ne.symm heq)
      let later : Finset (Fin m) := Finset.univ.filter (j < ·)
      have hmem : l ∈ later := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hsum : 0 ≤ ∑ q ∈ later, ((Ti.geometry.determination sign j).scale q z).re :=
        Finset.sum_nonneg fun q hq =>
          (hretained_pos q (Finset.mem_filter.mp hq).2.le).le
      have hsingle : ((Ti.geometry.determination sign j).scale l z).re ≤
          ∑ q ∈ later, ((Ti.geometry.determination sign j).scale q z).re :=
        Finset.single_le_sum (fun q hq => (hretained_pos q
          (Finset.mem_filter.mp hq).2.le).le) hmem
      have hside' := Ti.geometry.side_buffer sign j z hfringe
      have hweight : 2 ≤ Ti.geometry.sideWeight :=
        le_trans (le_add_of_nonneg_right X.extraWeight_nonneg)
          (le_trans hside Ti.side_weight_guard)
      have hle : ((Ti.geometry.determination sign j).scale l z).re ≤ s := by
        have hmul := mul_le_mul_of_nonneg_left hsingle (by linarith : 0 ≤ Ti.geometry.sideWeight)
        have hscalePos : 0 < Ti.path.scale j z.re := by
          simpa [FreePath.scale] using Real.exp_pos (Ti.path.referenceLog j z.re)
        have hdenPos : 0 < Ti.geometry.constant * Real.rpow
            (Ti.path.referenceLog j z.re) (Ti.geometry.sidePower + 1) :=
          mul_pos Ti.geometry.constant_positive
            (Real.rpow_pos_of_pos (by linarith [hL]) _)
        have hmargin : 0 ≤ Ti.path.scale j z.re /
            (Ti.geometry.constant * Real.rpow (Ti.path.referenceLog j z.re)
              (Ti.geometry.sidePower + 1)) :=
          div_nonneg hscalePos.le hdenPos.le
        have hsumBound : Ti.geometry.sideWeight *
            (∑ q ∈ later, ((Ti.geometry.determination sign j).scale q z).re) ≤ s := by
          have hsideBound : Ti.geometry.sideWeight *
              (∑ q ∈ later, ((Ti.geometry.determination sign j).scale q z).re) +
                (Ti.path.scale j z.re /
                  (Ti.geometry.constant * Real.rpow (Ti.path.referenceLog j z.re)
                    (Ti.geometry.sidePower + 1))) ≤ s := by
            simpa [s, later] using hside'
          exact (le_add_of_nonneg_right hmargin).trans hsideBound
        have htermpos := hretained_pos l (le_of_lt hlt)
        have htermBound := hmul.trans hsumBound
        nlinarith
      rw [abs_of_nonneg (le_of_lt (hretained_pos l hjl))]
      exact hle
  have hbuffer : Real.exp L /
      (T.commonBound * Real.rpow L (Ti.geometry.sidePower + 1)) ≤ s := by
    have hside' := Ti.geometry.side_buffer sign j z hfringe
    have hsumNonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
        ((Ti.geometry.determination sign j).scale l z).re := by
      apply Finset.sum_nonneg
      intro l hl
      exact (hretained_pos l (Finset.mem_filter.mp hl).2.le).le
    have hmargin : Ti.path.scale j z.re /
        (Ti.geometry.constant * Real.rpow L (Ti.geometry.sidePower + 1)) ≤ s := by
      dsimp [s] at hside' ⊢
      have hprod : 0 ≤ Ti.geometry.sideWeight *
          (∑ l ∈ Finset.univ.filter (j < ·),
            ((Ti.geometry.determination sign j).scale l z).re) :=
        mul_nonneg Ti.geometry.sideWeight_positive.le hsumNonneg
      linarith
    have hconstant : Ti.geometry.constant ≤ T.commonBound := T.geometry_bound i
    have hdenpos : 0 < Ti.geometry.constant * Real.rpow L
        (Ti.geometry.sidePower + 1) := by
      exact mul_pos Ti.geometry.constant_positive
        (Real.rpow_pos_of_pos (by linarith) _)
    have hdenle : Ti.geometry.constant * Real.rpow L (Ti.geometry.sidePower + 1) ≤
        T.commonBound * Real.rpow L (Ti.geometry.sidePower + 1) :=
      mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg (by linarith) _)
    have hquot := div_le_div_of_nonneg_left (Real.exp_nonneg L) hdenpos hdenle
    have hscale : Ti.path.scale j z.re = Real.exp L := by rfl
    rw [hscale] at hmargin
    dsimp [L] at hquot hmargin ⊢
    exact hquot.trans hmargin
  exact ⟨W, s, hW, hs.le, rfl, rfl, hnorm, hreal, hbuffer⟩

private theorem weightedFringe_weightBall (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι) (i : ι)
    (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hp : X.LabelWeighted array sign j α)
    {Mctrl : ℝ} {pwctrl : ℕ} {εctrl : VanishingModulus}
    (hctrl : ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos)
      X.boxRoom Mctrl pwctrl εctrl (T.test i))
    (herr : (T.test i).geometry.error.value z.re ≤ 1)
    (hgap : ∀ l : Fin m, j < l →
      0 ≤ (T.test i).path.referenceLog j z.re - (T.test i).path.referenceLog l z.re) :
    ∃ r : ℝ, 0 < r ∧ ∃ g : ComplexSpace (n + k) → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball ((T.test i).input z) r) ∧
      (∀ x ∈ Metric.ball ((T.test i).input z) r,
        binModulus X.extension X.binNode x = Real.exp (g x).re) ∧
      (∀ x ∈ Metric.ball ((T.test i).input z) r,
        ‖g x - g ((T.test i).input z)‖ ≤ 1) := by
  let Ti := T.test i
  let x₀ := Ti.input z
  let coeffNorm : ℝ := ∑ l : Fin m, |F.coefficient X.binNode l|
  obtain ⟨Lbg, hLbg, hbgLip⟩ := weightedFringe_background_lipschitz X X.binNode
  obtain ⟨Cpm, hCpm, hpm⟩ := X.point_motion
  let W : ℝ := Real.exp (Ti.path.referenceLog j z.re + 1)
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hW : 1 ≤ W := by
    dsimp [W]
    apply Real.one_le_exp_iff.mpr
    have h := Ti.geometry.reference_positive sign j j z.re hz.1
    linarith
  have hcoeff : 0 ≤ coeffNorm := Finset.sum_nonneg fun l _ => abs_nonneg _
  let η : ℝ := 1 / (4 * (coeffNorm + Lbg + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp [η]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hcoeff, hLbg]
  let C₀ : ℝ := max Cpm (Lbg + 1)
  have hC₀ : 1 ≤ C₀ := le_trans hCpm (le_max_left _ _)
  have hC₀L : Lbg ≤ C₀ := le_trans (by linarith [hLbg]) (le_max_right _ _)
  let r : ℝ := η / (C₀ * W) ^ (m + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hxbox : Ti.ordinary.value z ∈ X.boxRoom := hctrl.1 sign j z hz
  have hxbox' := X.boxRoom_sub hxbox
  have hx₀ord : complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) X.radius := by
    have hxOrdEq : complexOrdinaryPart x₀ = Ti.ordinary.value z := by
      funext q
      simp [x₀, PacketTest.input, complexOrdinaryPart, Fin.append_left]
    rw [hxOrdEq]
    exact hxbox'.2
  have hbgall : ∀ l : Fin m,
      (Ti.geometry.determination sign j).background z l =
        X.baseExtension.background (Ti.ordinary.value z) l := by
    intro l
    simpa [FlagChartExtension.restrict] using hctrl.2.1 sign j z hz l
  have hscales : ∀ l : Fin m,
      flagScales X.baseExtension x₀ l = (Ti.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale X.baseExtension Ti hz hbgall l
  have hscaleBound : ∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W := by
    intro l hjl
    have hangular := Ti.geometry.angular_real sign j l z hjl hz
    have hlogOrder : Ti.path.referenceLog l z.re ≤ Ti.path.referenceLog j z.re := by
      by_cases hlt : j < l
      · exact sub_nonneg.mp (hgap l hlt)
      · have hle : l ≤ j := le_of_not_gt hlt
        have heq : l = j := Fin.le_antisymm hle hjl
        subst l
        rfl
    rw [hscales l, BandDetermination.scale, Complex.norm_exp]
    have hreal : ((Ti.geometry.determination sign j).logarithm l z).re ≤
        Ti.path.referenceLog j z.re + 1 := by
      have hupper := (abs_le.mp hangular).2
      linarith [herr]
    dsimp [W]
    exact Real.exp_le_exp.mpr hreal
  let eps : ℝ := 1 / (4 * (coeffNorm + Lbg + 1))
  have heps : eps = η := rfl
  have hmotion : ∀ y, y ∈ Metric.ball x₀ r →
      (∀ l, j ≤ l → ‖flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l‖ ≤ eps) ∧
      complexOrdinaryPart y ∈ X.baseData.ordinaryDomain ∧
      complexOrdinaryPart y ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) := by
    intro y hy
    have hprod : Cpm * W ≤ C₀ * W := by
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hW0
    have hpow : (Cpm * W) ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) := by
      exact pow_le_pow_left₀ (by positivity) hprod _
    have hden : 0 < (Cpm * W) ^ (m + 1) := by positivity
    have hrmon : r ≤ eps / (Cpm * W) ^ (m + 1) := by
      dsimp [r, eps, η]
      exact div_le_div_of_nonneg_left (by positivity) hden hpow
    have hdist : ‖y - x₀‖ < eps / (Cpm * W) ^ (m + 1) := by
      have hy' := Metric.mem_ball.mp hy
      simpa [dist_eq_norm] using lt_of_lt_of_le hy' hrmon
    have hepspos : 0 < eps := by rw [heps]; exact hη
    have hmove := hpm j W eps hW hepspos hη1 x₀ y hx₀ord (hscaleBound) hdist
    have hscale := hmove.2.2.2.2
    have hord := hmove.2.1
    have hord2 : complexOrdinaryPart y ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hord
    exact ⟨hscale, hmove.1, hord2⟩
  let g : ComplexSpace (n + k) → ℂ := fun y =>
    (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
      X.baseExtension.background (complexOrdinaryPart y) X.binNode
  have hsupport : ∀ l : Fin m, F.coefficient X.binNode l ≠ 0 → j ≤ l := by
    have hjbin : j.val < X.binLimit := hp.2.2.2
    intro l hcoef
    by_cases hjb : j ≤ X.binNode
    · by_contra hnot
      have hlj : l < j := lt_of_not_ge hnot
      have hle : l ≤ X.binNode := le_trans (le_of_lt hlj) hjb
      exact hcoef (F.triangular X.binNode l hle)
    · have hblj : X.binNode < j := lt_of_not_ge hjb
      have hzero := X.bin_row_later l
      by_contra hnot
      have hlj : l < j := lt_of_not_ge hnot
      have hltBin : l.val + 1 < X.binLimit := by omega
      exact hcoef (hzero hltBin)
  refine ⟨r, hr, g, ?_, ?_, ?_⟩
  · have hsub : Metric.ball x₀ r ⊆ {y | complexOrdinaryPart y ∈ X.baseExtension.domain} := by
      intro y hy
      change complexOrdinaryPart y ∈ X.baseExtension.domain
      have hOrd := (hmotion y hy).2.1
      change complexOrdinaryPart y ∈ X.baseData.ordinaryDomain at hOrd
      exact hOrd.1.1.1
    have hsum : AnalyticOnNhd ℂ
        (fun y => ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l)
        (Metric.ball x₀ r) := by
      simpa only [Finset.sum_fn] using
        Finset.analyticOnNhd_sum (Finset.univ : Finset (Fin m)) (fun l hl =>
          analyticOnNhd_const.mul
            ((weightedFringe_analyticOnNhd_flagScales X.baseExtension l).mono hsub))
    have hbg : AnalyticOnNhd ℂ
        (fun y => X.baseExtension.background (complexOrdinaryPart y) X.binNode)
        (Metric.ball x₀ r) :=
      (analyticOnNhd_comp_complexOrdinaryPart (X.baseExtension.background_analytic X.binNode)).mono hsub
    change AnalyticOnNhd ℂ
      ((fun y => ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
        (fun y => X.baseExtension.background (complexOrdinaryPart y) X.binNode))
      (Metric.ball x₀ r)
    exact hsum.add hbg
  · intro y hy
    have hdep := weightedFringe_flagScaleVector_dependent F
      (X.baseExtension.background (complexOrdinaryPart y)) (complexFreePart y)
      (i := X.binNode) X.bin_dependent
    have hscaleDep : flagScales X.baseExtension y X.binNode = Complex.exp (g y) := by
      simpa [g, flagScales, flagScaleVector] using hdep
    change ‖flagScales X.extension y X.binNode‖ = Real.exp (g y).re
    have hext : flagScales X.extension y X.binNode = flagScales X.baseExtension y X.binNode := rfl
    rw [hext, hscaleDep, Complex.norm_exp]
  · intro y hy
    have hm := hmotion y hy
    let term : Fin m → ℂ := fun l => (F.coefficient X.binNode l : ℂ) *
      (flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l)
    have hterm : ∀ l, ‖term l‖ ≤ |F.coefficient X.binNode l| * eps := by
      intro l
      by_cases hc : F.coefficient X.binNode l = 0
      · simp [term, hc]
      · have hmove := hm.1 l (hsupport l hc)
        calc
          ‖term l‖ = ‖(F.coefficient X.binNode l : ℂ)‖ *
              ‖flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l‖ := by
                simp [term, norm_mul]
          _ = |F.coefficient X.binNode l| *
              ‖flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l‖ := by simp
          _ ≤ |F.coefficient X.binNode l| * eps :=
              mul_le_mul_of_nonneg_left hmove (abs_nonneg _)
    have hsumNorm : ‖∑ l : Fin m, term l‖ ≤ coeffNorm * eps := by
      calc
        _ ≤ ∑ l : Fin m, ‖term l‖ := norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |F.coefficient X.binNode l| * eps :=
          Finset.sum_le_sum (fun l hl => hterm l)
        _ = coeffNorm * eps := by dsimp [coeffNorm]; rw [Finset.sum_mul]
    have hord0 : complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hx₀ord
    have hordy := hm.2.2
    have hproj : ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ ≤ ‖y - x₀‖ := by
      change ‖fun q : Fin n => (y - x₀) (Fin.castAdd k q)‖ ≤ ‖y - x₀‖
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg (y - x₀))).2
      intro q
      exact norm_le_pi_norm (y - x₀) (Fin.castAdd k q)
    have hbgmove := hbgLip (complexOrdinaryPart y) (complexOrdinaryPart x₀) hordy hord0
    have hdist : ‖y - x₀‖ < r := by
      have h := Metric.mem_ball.mp hy
      simpa [dist_eq_norm] using h
    have hden1 : 1 ≤ (C₀ * W) ^ (m + 1) := by
      apply one_le_pow₀
      have hprod := mul_le_mul hC₀ hW (by norm_num) (by positivity)
      simpa using hprod
    have hrle : r ≤ eps := by
      dsimp [r, eps, η]
      apply (div_le_iff₀ (by positivity)).2
      have hmul := mul_le_mul_of_nonneg_left hden1 (by positivity : 0 ≤ 1 / (4 * (coeffNorm + Lbg + 1)))
      nlinarith [hmul]
    have hbgsmall : ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
        X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ ≤ Lbg * eps := by
      calc
        _ ≤ Lbg * ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ := hbgmove
        _ ≤ Lbg * ‖y - x₀‖ := mul_le_mul_of_nonneg_left hproj hLbg
        _ ≤ Lbg * r := mul_le_mul_of_nonneg_left (le_of_lt hdist) hLbg
        _ ≤ Lbg * eps := mul_le_mul_of_nonneg_left hrle hLbg
    have hsumEq :
        (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
          (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l) =
        ∑ l : Fin m, term l := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      dsimp [term]
      ring
    have heq : g y - g x₀ = (∑ l : Fin m, term l) +
        (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) := by
      simp only [g]
      calc
        _ = ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
              (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l)) +
              (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
                X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) := by ring
        _ = _ := by rw [hsumEq]
    calc
      ‖g y - g x₀‖ = ‖(∑ l : Fin m, term l) +
          (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
            X.baseExtension.background (complexOrdinaryPart x₀) X.binNode)‖ := by rw [heq]
      _ ≤ ‖∑ l : Fin m, term l‖ +
          ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
            X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ := norm_add_le _ _
      _ ≤ coeffNorm * eps + Lbg * eps := add_le_add hsumNorm hbgsmall
      _ ≤ 1 := by
        dsimp [eps]
        rw [show coeffNorm * (1 / (4 * (coeffNorm + Lbg + 1))) +
          Lbg * (1 / (4 * (coeffNorm + Lbg + 1))) =
            (coeffNorm + Lbg) / (4 * (coeffNorm + Lbg + 1)) by ring]
        apply (div_le_one₀ (by positivity)).2
        nlinarith [hcoeff, hLbg]

private theorem weightedFringe_weightBall_scaled (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι) (i : ι)
    (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hp : X.LabelWeighted array sign j α)
    {Mctrl : ℝ} {pwctrl : ℕ} {εctrl : VanishingModulus}
    (hctrl : ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos)
      X.boxRoom Mctrl pwctrl εctrl (T.test i))
    (herr : (T.test i).geometry.error.value z.re ≤ 1)
    (hgap : ∀ l : Fin m, j < l →
      0 ≤ (T.test i).path.referenceLog j z.re - (T.test i).path.referenceLog l z.re) :
    ∃ η C₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 1 ≤ C₀ ∧
      ∃ g : ComplexSpace (n + k) → ℂ,
        AnalyticOnNhd ℂ g (Metric.ball ((T.test i).input z)
          (η / (C₀ * Real.exp ((T.test i).path.referenceLog j z.re + 1)) ^ (m + 1))) ∧
        (∀ x ∈ Metric.ball ((T.test i).input z)
          (η / (C₀ * Real.exp ((T.test i).path.referenceLog j z.re + 1)) ^ (m + 1)),
          binModulus X.extension X.binNode x = Real.exp (g x).re) ∧
        (∀ x ∈ Metric.ball ((T.test i).input z)
          (η / (C₀ * Real.exp ((T.test i).path.referenceLog j z.re + 1)) ^ (m + 1)),
          ‖g x - g ((T.test i).input z)‖ ≤ 1) := by
  let Ti := T.test i
  let x₀ := Ti.input z
  let coeffNorm : ℝ := ∑ l : Fin m, |F.coefficient X.binNode l|
  obtain ⟨Lbg, hLbg, hbgLip⟩ := weightedFringe_background_lipschitz X X.binNode
  obtain ⟨Cpm, hCpm, hpm⟩ := X.point_motion
  let W : ℝ := Real.exp (Ti.path.referenceLog j z.re + 1)
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hW : 1 ≤ W := by
    dsimp [W]
    apply Real.one_le_exp_iff.mpr
    have h := Ti.geometry.reference_positive sign j j z.re hz.1
    linarith
  have hcoeff : 0 ≤ coeffNorm := Finset.sum_nonneg fun l _ => abs_nonneg _
  let η : ℝ := 1 / (4 * (coeffNorm + Lbg + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp [η]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hcoeff, hLbg]
  let C₀ : ℝ := max Cpm (Lbg + 1)
  have hC₀ : 1 ≤ C₀ := le_trans hCpm (le_max_left _ _)
  have hC₀L : Lbg ≤ C₀ := le_trans (by linarith [hLbg]) (le_max_right _ _)
  let r : ℝ := η / (C₀ * W) ^ (m + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hxbox : Ti.ordinary.value z ∈ X.boxRoom := hctrl.1 sign j z hz
  have hxbox' := X.boxRoom_sub hxbox
  have hx₀ord : complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) X.radius := by
    have hxOrdEq : complexOrdinaryPart x₀ = Ti.ordinary.value z := by
      funext q
      simp [x₀, PacketTest.input, complexOrdinaryPart, Fin.append_left]
    rw [hxOrdEq]
    exact hxbox'.2
  have hbgall : ∀ l : Fin m,
      (Ti.geometry.determination sign j).background z l =
        X.baseExtension.background (Ti.ordinary.value z) l := by
    intro l
    simpa [FlagChartExtension.restrict] using hctrl.2.1 sign j z hz l
  have hscales : ∀ l : Fin m,
      flagScales X.baseExtension x₀ l = (Ti.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale X.baseExtension Ti hz hbgall l
  have hscaleBound : ∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W := by
    intro l hjl
    have hangular := Ti.geometry.angular_real sign j l z hjl hz
    have hlogOrder : Ti.path.referenceLog l z.re ≤ Ti.path.referenceLog j z.re := by
      by_cases hlt : j < l
      · exact sub_nonneg.mp (hgap l hlt)
      · have hle : l ≤ j := le_of_not_gt hlt
        have heq : l = j := Fin.le_antisymm hle hjl
        subst l
        rfl
    rw [hscales l, BandDetermination.scale, Complex.norm_exp]
    have hreal : ((Ti.geometry.determination sign j).logarithm l z).re ≤
        Ti.path.referenceLog j z.re + 1 := by
      have hupper := (abs_le.mp hangular).2
      linarith [herr]
    dsimp [W]
    exact Real.exp_le_exp.mpr hreal
  let eps : ℝ := 1 / (4 * (coeffNorm + Lbg + 1))
  have heps : eps = η := rfl
  have hmotion : ∀ y, y ∈ Metric.ball x₀ r →
      (∀ l, j ≤ l → ‖flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l‖ ≤ eps) ∧
      complexOrdinaryPart y ∈ X.baseData.ordinaryDomain ∧
      complexOrdinaryPart y ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) := by
    intro y hy
    have hprod : Cpm * W ≤ C₀ * W := by
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hW0
    have hpow : (Cpm * W) ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) := by
      exact pow_le_pow_left₀ (by positivity) hprod _
    have hden : 0 < (Cpm * W) ^ (m + 1) := by positivity
    have hrmon : r ≤ eps / (Cpm * W) ^ (m + 1) := by
      dsimp [r, eps, η]
      exact div_le_div_of_nonneg_left (by positivity) hden hpow
    have hdist : ‖y - x₀‖ < eps / (Cpm * W) ^ (m + 1) := by
      have hy' := Metric.mem_ball.mp hy
      simpa [dist_eq_norm] using lt_of_lt_of_le hy' hrmon
    have hepspos : 0 < eps := by rw [heps]; exact hη
    have hmove := hpm j W eps hW hepspos hη1 x₀ y hx₀ord hscaleBound hdist
    have hscale := hmove.2.2.2.2
    have hord := hmove.2.1
    have hord2 : complexOrdinaryPart y ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hord
    exact ⟨hscale, hmove.1, hord2⟩
  let g : ComplexSpace (n + k) → ℂ := fun y =>
    (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
      X.baseExtension.background (complexOrdinaryPart y) X.binNode
  have hsupport : ∀ l : Fin m, F.coefficient X.binNode l ≠ 0 → j ≤ l := by
    have hjbin : j.val < X.binLimit := hp.2.2.2
    intro l hcoef
    by_cases hjb : j ≤ X.binNode
    · by_contra hnot
      have hlj : l < j := lt_of_not_ge hnot
      have hle : l ≤ X.binNode := le_trans (le_of_lt hlj) hjb
      exact hcoef (F.triangular X.binNode l hle)
    · have hzero := X.bin_row_later l
      by_contra hnot
      have hlj : l < j := lt_of_not_ge hnot
      have hltBin : l.val + 1 < X.binLimit := by omega
      exact hcoef (hzero hltBin)
  have hsub : Metric.ball x₀ r ⊆ {y | complexOrdinaryPart y ∈ X.baseExtension.domain} := by
    intro y hy
    change complexOrdinaryPart y ∈ X.baseExtension.domain
    have hOrd := (hmotion y hy).2.1
    change complexOrdinaryPart y ∈ X.baseData.ordinaryDomain at hOrd
    exact hOrd.1.1.1
  have hsum : AnalyticOnNhd ℂ
      (fun y => ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l)
      (Metric.ball x₀ r) := by
    simpa only [Finset.sum_fn] using
      Finset.analyticOnNhd_sum (Finset.univ : Finset (Fin m)) (fun l hl =>
        analyticOnNhd_const.mul
          ((weightedFringe_analyticOnNhd_flagScales X.baseExtension l).mono hsub))
  have hbg : AnalyticOnNhd ℂ
      (fun y => X.baseExtension.background (complexOrdinaryPart y) X.binNode)
      (Metric.ball x₀ r) :=
    (analyticOnNhd_comp_complexOrdinaryPart (X.baseExtension.background_analytic X.binNode)).mono hsub
  have hana : AnalyticOnNhd ℂ g (Metric.ball x₀ r) := by
    change AnalyticOnNhd ℂ
      ((fun y => ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
        (fun y => X.baseExtension.background (complexOrdinaryPart y) X.binNode))
      (Metric.ball x₀ r)
    exact hsum.add hbg
  have hmod : ∀ y ∈ Metric.ball x₀ r,
      binModulus X.extension X.binNode y = Real.exp (g y).re := by
    intro y hy
    have hdep := weightedFringe_flagScaleVector_dependent F
      (X.baseExtension.background (complexOrdinaryPart y)) (complexFreePart y)
      (i := X.binNode) X.bin_dependent
    have hscaleDep : flagScales X.baseExtension y X.binNode = Complex.exp (g y) := by
      simpa [g, flagScales, flagScaleVector] using hdep
    change ‖flagScales X.extension y X.binNode‖ = Real.exp (g y).re
    have hext : flagScales X.extension y X.binNode = flagScales X.baseExtension y X.binNode := rfl
    rw [hext, hscaleDep, Complex.norm_exp]
  have hosc : ∀ y ∈ Metric.ball x₀ r, ‖g y - g x₀‖ ≤ 1 := by
    intro y hy
    have hm := hmotion y hy
    let term : Fin m → ℂ := fun l => (F.coefficient X.binNode l : ℂ) *
      (flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l)
    have hterm : ∀ l, ‖term l‖ ≤ |F.coefficient X.binNode l| * eps := by
      intro l
      by_cases hc : F.coefficient X.binNode l = 0
      · simp [term, hc]
      · have hmove := hm.1 l (hsupport l hc)
        calc
          ‖term l‖ = ‖(F.coefficient X.binNode l : ℂ)‖ *
              ‖flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l‖ := by
                simp [term, norm_mul]
          _ = |F.coefficient X.binNode l| *
              ‖flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l‖ := by simp
          _ ≤ |F.coefficient X.binNode l| * eps :=
              mul_le_mul_of_nonneg_left hmove (abs_nonneg _)
    have hsumNorm : ‖∑ l : Fin m, term l‖ ≤ coeffNorm * eps := by
      calc
        _ ≤ ∑ l : Fin m, ‖term l‖ := norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |F.coefficient X.binNode l| * eps :=
          Finset.sum_le_sum (fun l hl => hterm l)
        _ = coeffNorm * eps := by dsimp [coeffNorm]; rw [Finset.sum_mul]
    have hord0 : complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hx₀ord
    have hordy := hm.2.2
    have hproj : ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ ≤ ‖y - x₀‖ := by
      change ‖fun q : Fin n => (y - x₀) (Fin.castAdd k q)‖ ≤ ‖y - x₀‖
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg (y - x₀))).2
      intro q
      exact norm_le_pi_norm (y - x₀) (Fin.castAdd k q)
    have hbgmove := hbgLip (complexOrdinaryPart y) (complexOrdinaryPart x₀) hordy hord0
    have hdist : ‖y - x₀‖ < r := by
      have h := Metric.mem_ball.mp hy
      simpa [dist_eq_norm] using h
    have hden1 : 1 ≤ (C₀ * W) ^ (m + 1) := by
      apply one_le_pow₀
      have hprod := mul_le_mul hC₀ hW (by norm_num) (by positivity)
      simpa using hprod
    have hrle : r ≤ eps := by
      dsimp [r, eps, η]
      apply (div_le_iff₀ (by positivity)).2
      have hmul := mul_le_mul_of_nonneg_left hden1
        (by positivity : 0 ≤ 1 / (4 * (coeffNorm + Lbg + 1)))
      nlinarith [hmul]
    have hbgsmall : ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
        X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ ≤ Lbg * eps := by
      calc
        _ ≤ Lbg * ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ := hbgmove
        _ ≤ Lbg * ‖y - x₀‖ := mul_le_mul_of_nonneg_left hproj hLbg
        _ ≤ Lbg * r := mul_le_mul_of_nonneg_left (le_of_lt hdist) hLbg
        _ ≤ Lbg * eps := mul_le_mul_of_nonneg_left hrle hLbg
    have hsumEq :
        (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
          (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l) =
        ∑ l : Fin m, term l := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      dsimp [term]
      ring
    have heq : g y - g x₀ = (∑ l : Fin m, term l) +
        (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) := by
      simp only [g]
      calc
        _ = ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
              (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l)) +
              (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
                X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) := by ring
        _ = _ := by rw [hsumEq]
    calc
      ‖g y - g x₀‖ = ‖(∑ l : Fin m, term l) +
          (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
            X.baseExtension.background (complexOrdinaryPart x₀) X.binNode)‖ := by rw [heq]
      _ ≤ ‖∑ l : Fin m, term l‖ +
          ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
            X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ := norm_add_le _ _
      _ ≤ coeffNorm * eps + Lbg * eps := add_le_add hsumNorm hbgsmall
      _ ≤ 1 := by
        dsimp [eps]
        rw [show coeffNorm * (1 / (4 * (coeffNorm + Lbg + 1))) +
          Lbg * (1 / (4 * (coeffNorm + Lbg + 1))) =
            (coeffNorm + Lbg) / (4 * (coeffNorm + Lbg + 1)) by ring]
        apply (div_le_one₀ (by positivity)).2
        nlinarith [hcoeff, hLbg]
  refine ⟨η, C₀, hη, hη1, hC₀, g, ?_, ?_, ?_⟩
  · simpa [x₀, Ti, W, r] using hana
  · intro y hy
    have hy' : y ∈ Metric.ball x₀ r := by simpa [x₀, Ti, W, r] using hy
    exact hmod y hy'
  · intro y hy
    have hy' : y ∈ Metric.ball x₀ r := by simpa [x₀, Ti, W, r] using hy
    exact hosc y hy'

private def weightedFringe_weightEta (X : MixedWeightedChart word A) : ℝ :=
  let coeffNorm : ℝ := ∑ l : Fin m, |F.coefficient X.binNode l|
  let Lbg : ℝ := Classical.choose (weightedFringe_background_lipschitz X X.binNode)
  1 / (4 * (coeffNorm + Lbg + 1))

private def weightedFringe_weightRadiusConstant (X : MixedWeightedChart word A) : ℝ :=
  let Lbg : ℝ := Classical.choose (weightedFringe_background_lipschitz X X.binNode)
  let Cpm : ℝ := Classical.choose X.point_motion
  max Cpm (Lbg + 1)

private theorem weightedFringe_weightBall_uniform (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι) (i : ι)
    (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hp : X.LabelWeighted array sign j α)
    {Mctrl : ℝ} {pwctrl : ℕ} {εctrl : VanishingModulus}
    (hctrl : ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos)
      X.boxRoom Mctrl pwctrl εctrl (T.test i))
    (W : ℝ) (hW : 1 ≤ W)
    (hscales : ∀ l : Fin m, j ≤ l →
      ‖flagScales X.baseExtension ((T.test i).input z) l‖ ≤ W) :
    ∃ g : ComplexSpace (n + k) → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball ((T.test i).input z)
        (weightedFringe_weightEta X /
          (weightedFringe_weightRadiusConstant X * W) ^ (m + 1))) ∧
      (∀ x ∈ Metric.ball ((T.test i).input z)
        (weightedFringe_weightEta X /
          (weightedFringe_weightRadiusConstant X * W) ^ (m + 1)),
        binModulus X.extension X.binNode x = Real.exp (g x).re) ∧
      (∀ x ∈ Metric.ball ((T.test i).input z)
        (weightedFringe_weightEta X /
          (weightedFringe_weightRadiusConstant X * W) ^ (m + 1)),
        ‖g x - g ((T.test i).input z)‖ ≤ 1) := by
  let Ti := T.test i
  let x₀ := Ti.input z
  let coeffNorm : ℝ := ∑ l : Fin m, |F.coefficient X.binNode l|
  let Lbg : ℝ := Classical.choose (weightedFringe_background_lipschitz X X.binNode)
  let Cpm : ℝ := Classical.choose X.point_motion
  let η : ℝ := 1 / (4 * (coeffNorm + Lbg + 1))
  let C₀ : ℝ := max Cpm (Lbg + 1)
  have hLbg : 0 ≤ Lbg := (Classical.choose_spec
    (weightedFringe_background_lipschitz X X.binNode)).1
  have hbgLip := (Classical.choose_spec
    (weightedFringe_background_lipschitz X X.binNode)).2
  have hCpm : 1 ≤ Cpm := (Classical.choose_spec X.point_motion).1
  have hpm := (Classical.choose_spec X.point_motion).2
  have hcoeff : 0 ≤ coeffNorm := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp [η]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hcoeff, hLbg]
  have hC₀ : 1 ≤ C₀ := le_trans hCpm (le_max_left _ _)
  have hC₀L : Lbg ≤ C₀ := le_trans (by linarith [hLbg]) (le_max_right _ _)
  have hηeq : weightedFringe_weightEta X = η := rfl
  have hCeq : weightedFringe_weightRadiusConstant X = C₀ := rfl
  have hxbox : Ti.ordinary.value z ∈ X.boxRoom := hctrl.1 sign j z hz
  have hxbox' := X.boxRoom_sub hxbox
  have hx₀ord : complexOrdinaryPart x₀ ∈
      Metric.ball (fun q => (b q : ℂ)) X.radius := by
    have hxOrdEq : complexOrdinaryPart x₀ = Ti.ordinary.value z := by
      funext q
      simp [x₀, PacketTest.input, complexOrdinaryPart, Fin.append_left]
    rw [hxOrdEq]
    exact hxbox'.2
  have hbgall : ∀ l : Fin m,
      (Ti.geometry.determination sign j).background z l =
        X.baseExtension.background (Ti.ordinary.value z) l := by
    intro l
    simpa [FlagChartExtension.restrict] using hctrl.2.1 sign j z hz l
  have hscales₀ : ∀ l : Fin m,
      flagScales X.baseExtension x₀ l = (Ti.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale X.baseExtension Ti hz hbgall l
  have hscaleBound : ∀ l : Fin m, j ≤ l →
      ‖flagScales X.baseExtension x₀ l‖ ≤ W := by
    intro l hjl
    simpa [x₀] using hscales l hjl
  let r : ℝ := η / (C₀ * W) ^ (m + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hmotion : ∀ y, y ∈ Metric.ball x₀ r →
      (∀ l, j ≤ l →
        ‖flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l‖ ≤ η) ∧
      complexOrdinaryPart y ∈ X.baseData.ordinaryDomain ∧
      complexOrdinaryPart y ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) := by
    intro y hy
    have hprod : Cpm * W ≤ C₀ * W :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hpow : (Cpm * W) ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hprod _
    have hdist : ‖y - x₀‖ < η / (Cpm * W) ^ (m + 1) := by
      have hy' := Metric.mem_ball.mp hy
      have hrmon : r ≤ η / (Cpm * W) ^ (m + 1) := by
        dsimp [r]
        exact div_le_div_of_nonneg_left hη.le (by positivity) hpow
      exact lt_of_lt_of_le (by simpa [dist_eq_norm] using hy') hrmon
    have hmove := hpm j W η hW hη hη1 x₀ y hx₀ord hscaleBound hdist
    have hOrd2 : complexOrdinaryPart y ∈
        Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hmove.2.1
    exact ⟨hmove.2.2.2.2, hmove.1, hOrd2⟩
  let g : ComplexSpace (n + k) → ℂ := fun y =>
    (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
      X.baseExtension.background (complexOrdinaryPart y) X.binNode
  have hsupport : ∀ l : Fin m, F.coefficient X.binNode l ≠ 0 → j ≤ l := by
    have hjbin : j.val < X.binLimit := hp.2.2.2
    intro l hcoef
    by_cases hjb : j ≤ X.binNode
    · by_contra hnot
      exact hcoef (F.triangular X.binNode l (le_trans (le_of_lt (lt_of_not_ge hnot)) hjb))
    · have hzero := X.bin_row_later l
      by_contra hnot
      have hltBin : l.val + 1 < X.binLimit := by omega
      exact hcoef (hzero hltBin)
  have hsub : Metric.ball x₀ r ⊆ {y | complexOrdinaryPart y ∈ X.baseExtension.domain} := by
    intro y hy
    change complexOrdinaryPart y ∈ X.baseExtension.domain
    have hOrd := (hmotion y hy).2.1
    change complexOrdinaryPart y ∈ X.baseData.ordinaryDomain at hOrd
    exact hOrd.1.1.1
  have hsum : AnalyticOnNhd ℂ
      (fun y => ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l)
      (Metric.ball x₀ r) := by
    simpa only [Finset.sum_fn] using Finset.analyticOnNhd_sum
      (Finset.univ : Finset (Fin m)) (fun l _ => analyticOnNhd_const.mul
        ((weightedFringe_analyticOnNhd_flagScales X.baseExtension l).mono hsub))
  have hbg : AnalyticOnNhd ℂ
      (fun y => X.baseExtension.background (complexOrdinaryPart y) X.binNode)
      (Metric.ball x₀ r) :=
    (analyticOnNhd_comp_complexOrdinaryPart
      (X.baseExtension.background_analytic X.binNode)).mono hsub
  have hana : AnalyticOnNhd ℂ g (Metric.ball x₀ r) := by
    change AnalyticOnNhd ℂ
      ((fun y => ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
        (fun y => X.baseExtension.background (complexOrdinaryPart y) X.binNode))
      (Metric.ball x₀ r)
    exact hsum.add hbg
  have hmod : ∀ y ∈ Metric.ball x₀ r,
      binModulus X.extension X.binNode y = Real.exp (g y).re := by
    intro y hy
    have hdep := weightedFringe_flagScaleVector_dependent F
      (X.baseExtension.background (complexOrdinaryPart y)) (complexFreePart y)
      (i := X.binNode) X.bin_dependent
    have hscaleDep : flagScales X.baseExtension y X.binNode = Complex.exp (g y) := by
      simpa [g, flagScales, flagScaleVector] using hdep
    change ‖flagScales X.extension y X.binNode‖ = Real.exp (g y).re
    have hext : flagScales X.extension y X.binNode = flagScales X.baseExtension y X.binNode := rfl
    rw [hext, hscaleDep, Complex.norm_exp]
  have hosc : ∀ y ∈ Metric.ball x₀ r, ‖g y - g x₀‖ ≤ 1 := by
    intro y hy
    have hm := hmotion y hy
    let term : Fin m → ℂ := fun l => (F.coefficient X.binNode l : ℂ) *
      (flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l)
    have hterm : ∀ l, ‖term l‖ ≤ |F.coefficient X.binNode l| * η := by
      intro l
      by_cases hc : F.coefficient X.binNode l = 0
      · simp [term, hc]
      · have hmove := hm.1 l (hsupport l hc)
        calc
          ‖term l‖ = |F.coefficient X.binNode l| *
              ‖flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l‖ := by
                simp [term, norm_mul]
          _ ≤ |F.coefficient X.binNode l| * η :=
              mul_le_mul_of_nonneg_left hmove (abs_nonneg _)
    have hsumNorm : ‖∑ l : Fin m, term l‖ ≤ coeffNorm * η := by
      calc
        _ ≤ ∑ l : Fin m, ‖term l‖ := norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |F.coefficient X.binNode l| * η :=
          Finset.sum_le_sum (fun l _ => hterm l)
        _ = coeffNorm * η := by dsimp [coeffNorm]; rw [Finset.sum_mul]
    have hord0 : complexOrdinaryPart x₀ ∈
        Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hx₀ord
    have hbgmove := hbgLip (complexOrdinaryPart y) (complexOrdinaryPart x₀)
      (hm.2.2) hord0
    have hdist : ‖y - x₀‖ < r := by
      have hy' := Metric.mem_ball.mp hy
      simpa [dist_eq_norm] using hy'
    have hproj : ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ ≤ ‖y - x₀‖ := by
      change ‖fun q : Fin n => (y - x₀) (Fin.castAdd k q)‖ ≤ ‖y - x₀‖
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg (y - x₀))).2
        (fun q => norm_le_pi_norm (y - x₀) (Fin.castAdd k q))
    have hden1 : 1 ≤ (C₀ * W) ^ (m + 1) := by
      apply one_le_pow₀
      exact one_le_mul_of_one_le_of_one_le hC₀ hW
    have hrle : r ≤ η := by
      dsimp [r]
      apply (div_le_iff₀ (by positivity)).2
      have hmul := mul_le_mul_of_nonneg_left hden1 (by positivity : 0 ≤ η)
      nlinarith
    have hbgsmall : ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
        X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ ≤ Lbg * η := by
      calc
        _ ≤ Lbg * ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ :=
          hbgLip _ _ (hm.2.2) hord0
        _ ≤ Lbg * ‖y - x₀‖ := mul_le_mul_of_nonneg_left hproj hLbg
        _ ≤ Lbg * r := mul_le_mul_of_nonneg_left (le_of_lt hdist) hLbg
        _ ≤ Lbg * η := mul_le_mul_of_nonneg_left hrle hLbg
    have hsumEq :
        (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
          (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l) =
        ∑ l : Fin m, term l := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      dsimp [term]
      ring
    have heq : g y - g x₀ = (∑ l : Fin m, term l) +
        (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) := by
      simp only [g]
      rw [← hsumEq]
      ring
    calc
      ‖g y - g x₀‖ = ‖(∑ l : Fin m, term l) +
          (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
            X.baseExtension.background (complexOrdinaryPart x₀) X.binNode)‖ := by rw [heq]
      _ ≤ ‖∑ l : Fin m, term l‖ +
          ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
            X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ := norm_add_le _ _
      _ ≤ coeffNorm * η + Lbg * η := add_le_add hsumNorm hbgsmall
      _ ≤ 1 := by
        dsimp [η]
        rw [show coeffNorm * (1 / (4 * (coeffNorm + Lbg + 1))) +
          Lbg * (1 / (4 * (coeffNorm + Lbg + 1))) =
            (coeffNorm + Lbg) / (4 * (coeffNorm + Lbg + 1)) by ring]
        apply (div_le_one₀ (by positivity)).2
        nlinarith [hcoeff, hLbg]
  refine ⟨g, ?_, ?_, ?_⟩
  · simpa [x₀, Ti, r, hηeq, hCeq] using hana
  · intro y hy
    have hy' : y ∈ Metric.ball x₀ r := by simpa [x₀, Ti, r, hηeq, hCeq] using hy
    exact hmod y hy'
  · intro y hy
    have hy' : y ∈ Metric.ball x₀ r := by simpa [x₀, Ti, r, hηeq, hCeq] using hy
    exact hosc y hy'

private theorem weightedFringe_complexIndependentJet_eventuallyEq {d : ℕ}
    {f g : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (h : f =ᶠ[𝓝 x] g) (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w f =ᶠ[𝓝 x] complexIndependentJet w g := by
  induction w with
  | nil => exact h
  | cons slot w ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [complexIndependentJet, hy]

private theorem weightedFringe_complexIndependentJet_zero {d : ℕ} :
    ∀ w : List (ComplexDerivativeSlot d), ∀ x,
      complexIndependentJet w (fun _ => (0 : ℂ)) x = 0 := by
  intro w
  induction w with
  | nil => intro x; rfl
  | cons slot w ih =>
      intro x
      have hfun : complexIndependentJet w (fun _ => (0 : ℂ)) = fun _ => 0 := funext ih
      simp [complexIndependentJet, hfun]

private theorem weightedFringe_complexIndependentJet_add {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (w : List (ComplexDerivativeSlot d))
    {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet w (fun y => f y + g y) x =
      complexIndependentJet w f x + complexIndependentJet w g x := by
  have hfAt : ContDiffAt ℝ ((w.length : ℕ) : WithTop ℕ∞) f x :=
    ((hf.of_le (by simp)).contDiffAt (hU.mem_nhds hx))
  have hgAt : ContDiffAt ℝ ((w.length : ℕ) : WithTop ℕ∞) g x :=
    ((hg.of_le (by simp)).contDiffAt (hU.mem_nhds hx))
  calc
    complexIndependentJet w (fun y => f y + g y) x =
        (iteratedFDeriv ℝ w.length (fun y => f y + g y) x) (Hilbert16.ImplicitSymbols.jetDirs w) :=
      Hilbert16.ImplicitSymbols.complexIndependentJet_eq_iteratedFDeriv
        (fun y => f y + g y) w (hf.add hg) hU x hx
    _ = ((iteratedFDeriv ℝ w.length f x) + (iteratedFDeriv ℝ w.length g x))
        (Hilbert16.ImplicitSymbols.jetDirs w) := by
      change (iteratedFDeriv ℝ w.length (f + g) x)
        (Hilbert16.ImplicitSymbols.jetDirs w) = _
      rw [iteratedFDeriv_add_apply (i := w.length) hfAt hgAt]
    _ = complexIndependentJet w f x + complexIndependentJet w g x := by
      rw [ContinuousMultilinearMap.add_apply]
      rw [← Hilbert16.ImplicitSymbols.complexIndependentJet_eq_iteratedFDeriv f w hf hU x hx,
        ← Hilbert16.ImplicitSymbols.complexIndependentJet_eq_iteratedFDeriv g w hg hU x hx]

private theorem weightedFringe_complexIndependentJet_finset_sum {d : ℕ} {κ : Type}
    (s : Finset κ) (f : κ → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ∀ a ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f a) U)
    (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet w (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, complexIndependentJet w (f a) x := by
  classical
  revert hf x
  induction s using Finset.induction_on with
  | empty =>
      intro hf x hx
      simp [weightedFringe_complexIndependentJet_zero]
  | @insert a s ha ih =>
      intro hf x hx
      have htail : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b ∈ s, f b y) U :=
        ContDiffOn.sum (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      have hfun : (fun y => ∑ b ∈ insert a s, f b y) =
          fun y => f a y + ∑ b ∈ s, f b y := by
        funext y
        simp [Finset.sum_insert, ha]
      rw [hfun, weightedFringe_complexIndependentJet_add hU
        (hf a (Finset.mem_insert_self a s)) htail w hx, ih
        (fun b hb => hf b (Finset.mem_insert_of_mem hb)) hx]
      simp [Finset.sum_insert, ha]

private def weightedFringeWords (N : ℕ) : Finset (List (ComplexDerivativeSlot (n + k))) := by
  classical
  exact (Finset.range (N + 1)).biUnion fun q =>
    (Finset.univ : Finset (Fin q → ComplexDerivativeSlot (n + k))).image List.ofFn

private theorem weightedFringe_mem_words {v : List (ComplexDerivativeSlot (n + k))}
    {N : ℕ} (hv : v.length ≤ N) : v ∈ weightedFringeWords (n := n) (k := k) N := by
  classical
  rw [weightedFringeWords, Finset.mem_biUnion]
  refine ⟨v.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hv), ?_⟩
  rw [Finset.mem_image]
  exact ⟨List.get v, Finset.mem_univ _, List.ofFn_get v⟩

private theorem weightedFringe_cauchy_jet_bound {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {R M : ℝ}
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M) (hM : 0 ≤ M)
    (hR : 0 < R) (hR1 : R ≤ 1) (N : ℕ) :
    ∀ v : List (ComplexDerivativeSlot d), v.length ≤ N →
      ‖complexIndependentJet v f x‖ ≤ M * (((N : ℝ) + 1) / R) ^ N := by
  intro v hv
  let δ : ℝ := R / ((N : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlen : (v.length : ℝ) ≤ N := by exact_mod_cast hv
  have hratio : (v.length : ℝ) / ((N : ℝ) + 1) < 1 := by
    apply (div_lt_one (by positivity)).2
    linarith
  have hsmall : (v.length : ℝ) * δ < R := by
    dsimp [δ]
    have := mul_lt_mul_of_pos_right hratio hR
    convert this using 1 <;> field_simp
  have hcenter : x ∈ Metric.ball x (R - (v.length : ℝ) * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using (sub_pos.mpr hsmall)
  have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    hana hbnd v hδ (y := x) hcenter
  have hQ : 1 ≤ ((N : ℝ) + 1) / R := by
    rw [one_le_div hR]
    linarith
  have hinv : δ⁻¹ = ((N : ℝ) + 1) / R := by
    dsimp [δ]
    field_simp
  calc
    ‖complexIndependentJet v f x‖ ≤ M / δ ^ v.length := hcauchy
    _ = M * (((N : ℝ) + 1) / R) ^ v.length := by
      rw [div_eq_mul_inv, ← inv_pow, hinv]
    _ ≤ M * (((N : ℝ) + 1) / R) ^ N := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hv) hM

private theorem weightedFringe_cauchy_ball_bundle {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {R₀ r M : ℝ}
    (hR₀ : 0 < R₀) (hr : 0 < r) (hrR₀ : r ≤ R₀) (hr1 : r ≤ 1)
    (hana₀ : AnalyticOnNhd ℂ f (Metric.ball x R₀))
    (hbnd₀ : ∀ y ∈ Metric.ball x R₀, ‖f y‖ ≤ M) (hM : 0 ≤ M) (N : ℕ) :
    AnalyticOnNhd ℂ f (Metric.ball x r) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball x r) ∧
    ∀ v : List (ComplexDerivativeSlot d), v.length ≤ N →
      ‖complexIndependentJet v f x‖ ≤ M * (((N : ℝ) + 1) / r) ^ N := by
  have hana : AnalyticOnNhd ℂ f (Metric.ball x r) :=
    hana₀.mono (Metric.ball_subset_ball hrR₀)
  have hcont : ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball x r) :=
    (hana.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have hbnd : ∀ y ∈ Metric.ball x r, ‖f y‖ ≤ M :=
    fun y hy => hbnd₀ y (Metric.ball_subset_ball hrR₀ hy)
  exact ⟨hana, hcont, weightedFringe_cauchy_jet_bound hana hbnd hM hr hr1 N⟩

private theorem weightedFringe_productFactors_exp
    (B Mw Me rw re c s : ℝ) (N : ℕ)
    (hB : 0 ≤ B) (hMw : 0 ≤ Mw) (hMe : 0 ≤ Me)
    (hrw : 0 < rw) (hre : 0 < re) :
    let B₁ := max 1 B
    let Mw₁ := max 1 Mw
    let Me₁ := max 1 Me
    let Aw := (N : ℝ) * (-Real.log rw)
    let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
    let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
      (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
    0 ≤ Real.log (max 1 Gfac) ∧
      B * (Mw / rw ^ N) *
        (Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N) ≤
          Real.exp (Real.log (max 1 Gfac) : ℝ) := by
  let B₁ := max 1 B
  let Mw₁ := max 1 Mw
  let Me₁ := max 1 Me
  let Aw := (N : ℝ) * (-Real.log rw)
  let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
  let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
    (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
  have hB₁ : B ≤ B₁ := le_max_right _ _
  have hMw₁ : Mw ≤ Mw₁ := le_max_right _ _
  have hMe₁ : Me ≤ Me₁ := le_max_right _ _
  have hInv : rw⁻¹ = Real.exp (-Real.log rw) := by
    rw [Real.exp_neg, Real.exp_log hrw]
  have hInvPow : (rw⁻¹) ^ N = Real.exp Aw := by
    calc
      (rw⁻¹) ^ N = (Real.exp (-Real.log rw)) ^ N := by rw [hInv]
      _ = Real.exp ((N : ℝ) * (-Real.log rw)) := by rw [Real.exp_nat_mul]
      _ = Real.exp Aw := rfl
  have hWeight : Mw / rw ^ N ≤ Mw₁ * Real.exp Aw := by
    calc
      Mw / rw ^ N = Mw * (rw⁻¹) ^ N := by rw [div_eq_mul_inv, inv_pow]
      _ = Mw * Real.exp Aw := by rw [hInvPow]
      _ ≤ Mw₁ * Real.exp Aw :=
        mul_le_mul_of_nonneg_right hMw₁ (Real.exp_nonneg _)
  have ha : 0 < (N : ℝ) + 1 := by positivity
  have hratio : 0 < ((N : ℝ) + 1) / re := div_pos ha hre
  have hratioPow : (((N : ℝ) + 1) / re) ^ N = Real.exp Ae := by
    calc
      (((N : ℝ) + 1) / re) ^ N =
          (Real.exp (Real.log (((N : ℝ) + 1) / re))) ^ N := by
        rw [Real.exp_log hratio]
      _ = Real.exp ((N : ℝ) * Real.log (((N : ℝ) + 1) / re)) := by
        rw [Real.exp_nat_mul]
      _ = Real.exp ((N : ℝ) *
          (Real.log ((N : ℝ) + 1) - Real.log re)) := by
        rw [Real.log_div ha.ne' hre.ne']
      _ = Real.exp Ae := rfl
  have hExtract : Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N ≤
      Me₁ * Real.exp (c * s) * Real.exp Ae := by
    rw [hratioPow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMe₁ (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hleft : B * (Mw / rw ^ N) ≤ B₁ * (Mw₁ * Real.exp Aw) := by
    exact mul_le_mul hB₁ hWeight
      (div_nonneg hMw (pow_nonneg hrw.le _)) (by positivity)
  have hbound : B * (Mw / rw ^ N) *
      (Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N) ≤ Gfac := by
    calc
      _ ≤ (B₁ * (Mw₁ * Real.exp Aw)) *
          (Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N) :=
        mul_le_mul_of_nonneg_right hleft (by positivity)
      _ ≤ (B₁ * (Mw₁ * Real.exp Aw)) *
          (Me₁ * Real.exp (c * s) * Real.exp Ae) :=
        mul_le_mul_of_nonneg_left hExtract (by positivity)
      _ = Gfac := by dsimp [Gfac]; ring
  have hG : 0 ≤ Real.log (max 1 Gfac) :=
    Real.log_nonneg (le_max_left _ _)
  have hfac : Gfac ≤ max 1 Gfac := le_max_right _ _
  have hmaxpos : 0 < max 1 Gfac := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmaxeq : max 1 Gfac = Real.exp (Real.log (max 1 Gfac)) := by
    exact (Real.exp_log hmaxpos).symm
  exact ⟨hG, hbound.trans (hfac.trans_eq hmaxeq)⟩

private theorem weightedFringe_productFactors_log_exact
    (B Mw Me rw re c s : ℝ) (N : ℕ)
    (hrw : 0 < rw) (hrw1 : rw ≤ 1) (hre : 0 < re) (hre1 : re ≤ 1)
    (hcs : 0 ≤ c * s) :
    let B₁ := max 1 B
    let Mw₁ := max 1 Mw
    let Me₁ := max 1 Me
    let Aw := (N : ℝ) * (-Real.log rw)
    let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
    let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
      (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
    Real.log (max 1 Gfac) =
      Real.log B₁ + Real.log Mw₁ + Aw + Real.log Me₁ + c * s + Ae := by
  let B₁ := max 1 B
  let Mw₁ := max 1 Mw
  let Me₁ := max 1 Me
  let Aw := (N : ℝ) * (-Real.log rw)
  let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
  let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
    (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
  have hlogrw : Real.log rw ≤ 0 := Real.log_nonpos hrw.le hrw1
  have hlogre : Real.log re ≤ 0 := Real.log_nonpos hre.le hre1
  have hN1 : 1 ≤ (N : ℝ) + 1 := by
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hlogN : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg hN1
  have hAw : 0 ≤ Aw := by
    dsimp [Aw]
    exact mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr hlogrw)
  have hAe : 0 ≤ Ae := by
    dsimp [Ae]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by linarith))
  have hExpAw : 1 ≤ Real.exp Aw := Real.one_le_exp_iff.mpr hAw
  have hExpCs : 1 ≤ Real.exp (c * s) := Real.one_le_exp_iff.mpr hcs
  have hExpAe : 1 ≤ Real.exp Ae := Real.one_le_exp_iff.mpr hAe
  have hB₁ : 1 ≤ B₁ := le_max_left _ _
  have hMw₁ : 1 ≤ Mw₁ := le_max_left _ _
  have hMe₁ : 1 ≤ Me₁ := le_max_left _ _
  have hA : 1 ≤ Mw₁ * Real.exp Aw := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ Mw₁ * Real.exp Aw :=
        mul_le_mul hMw₁ hExpAw (by norm_num) (by linarith [hMw₁])
  have hC : 1 ≤ Me₁ * (Real.exp (c * s) * Real.exp Ae) := by
    have hinner : 1 ≤ Real.exp (c * s) * Real.exp Ae :=
      by
        calc
          1 = 1 * 1 := by ring
          _ ≤ Real.exp (c * s) * Real.exp Ae :=
            mul_le_mul hExpCs hExpAe (by norm_num) (by linarith [hExpCs])
    calc
      1 = 1 * 1 := by ring
      _ ≤ Me₁ * (Real.exp (c * s) * Real.exp Ae) :=
        mul_le_mul hMe₁ hinner (by norm_num) (by linarith [hMe₁])
  have hGfac : 1 ≤ Gfac := by
    dsimp [Gfac]
    have hinner : 1 ≤ (Mw₁ * Real.exp Aw) *
        (Me₁ * (Real.exp (c * s) * Real.exp Ae)) := by
      simpa using mul_le_mul hA hC (by norm_num) (by linarith [hA])
    calc
      1 = 1 * 1 := by ring
      _ ≤ B₁ * ((Mw₁ * Real.exp Aw) * (Me₁ *
          (Real.exp (c * s) * Real.exp Ae))) := by
        simpa using mul_le_mul hB₁ hinner (by norm_num) (by linarith [hB₁])
  have hlog : Real.log Gfac =
      Real.log B₁ + Real.log Mw₁ + Aw + Real.log Me₁ + c * s + Ae := by
    dsimp [Gfac]
    have hBpos : 0 < B₁ := lt_of_lt_of_le zero_lt_one hB₁
    have hMwpos : 0 < Mw₁ := lt_of_lt_of_le zero_lt_one hMw₁
    have hMepos : 0 < Me₁ := lt_of_lt_of_le zero_lt_one hMe₁
    have hApos : 0 < Mw₁ * Real.exp Aw := lt_of_lt_of_le zero_lt_one hA
    have hCpos : 0 < Me₁ * (Real.exp (c * s) * Real.exp Ae) := lt_of_lt_of_le zero_lt_one hC
    rw [Real.log_mul hBpos.ne' (mul_ne_zero hApos.ne' hCpos.ne'),
      Real.log_mul hApos.ne' hCpos.ne',
      Real.log_mul hMwpos.ne' (Real.exp_ne_zero _),
      Real.log_mul hMepos.ne' (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)),
      Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp, Real.log_exp]
    ring
  change Real.log (max 1 Gfac) =
    Real.log B₁ + Real.log Mw₁ + Aw + Real.log Me₁ + c * s + Ae
  rw [max_eq_right hGfac]
  exact hlog

private theorem weightedFringe_negLog_regular_radius
    (d : ℕ) (ε C W c s : ℝ)
    (hε : 0 < ε) (hC : 0 < C) (hW : 0 < W) :
    -Real.log (ε * Real.exp (-(c * s)) / (C * W) ^ d) =
      -Real.log ε + c * s + (d : ℝ) * (Real.log C + Real.log W) := by
  have hbase : 0 < C * W := mul_pos hC hW
  have hden : 0 < (C * W) ^ d := pow_pos hbase d
  have hnum : 0 < ε * Real.exp (-(c * s)) := mul_pos hε (Real.exp_pos _)
  rw [Real.log_div hnum.ne' hden.ne', Real.log_mul hε.ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_pow, Real.log_mul hC.ne' hW.ne']
  push_cast
  ring

private theorem weightedFringe_negLog_pole_radius
    (d Np : ℕ) (ε δ C W c s : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C) (hW : 0 < W) :
    -Real.log (ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (d + Np)) =
      -Real.log ε + (Np : ℝ) * (-Real.log δ) + c * s +
        ((d + Np : ℕ) : ℝ) * (Real.log C + Real.log W) := by
  have hbase : 0 < C * W := mul_pos hC hW
  have hden : 0 < (C * W) ^ (d + Np) := pow_pos hbase _
  have hdelta : δ ^ Np ≠ 0 := pow_ne_zero _ hδ.ne'
  have hnum0 : 0 < ε * δ ^ Np := mul_pos hε (pow_pos hδ Np)
  have hnum : 0 < ε * δ ^ Np * Real.exp (-(c * s)) :=
    mul_pos hnum0 (Real.exp_pos _)
  rw [Real.log_div hnum.ne' hden.ne', Real.log_mul hnum0.ne' (Real.exp_ne_zero _),
    Real.log_mul hε.ne' hdelta, Real.log_pow, Real.log_exp, Real.log_pow,
    Real.log_mul hC.ne' hW.ne']
  push_cast
  ring

private theorem weightedFringe_regular_product_log (B Mw Me η ε Cw C W c s L : ℝ)
    (d N : ℕ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hCw : 1 ≤ Cw) (hC : 1 ≤ C) (hW : W = Real.exp (L + 1))
    (hrw : 0 < η / (Cw * W) ^ d)
    (hrw1 : η / (Cw * W) ^ d ≤ 1)
    (hre : 0 < ε * Real.exp (-(c * s)) / (C * W) ^ d)
    (hre1 : ε * Real.exp (-(c * s)) / (C * W) ^ d ≤ 1)
    (hcs : 0 ≤ c * s) :
    let rw := η / (Cw * W) ^ d
    let re := ε * Real.exp (-(c * s)) / (C * W) ^ d
    let B₁ := max 1 B
    let Mw₁ := max 1 Mw
    let Me₁ := max 1 Me
    let Aw := (N : ℝ) * (-Real.log rw)
    let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
    let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
      (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
    Real.log (max 1 Gfac) =
      Real.log B₁ + Real.log Mw₁ + (N : ℝ) * (-Real.log η) +
        (N : ℝ) * (d : ℝ) * (Real.log Cw + L + 1) + Real.log Me₁ +
        (N : ℝ) * Real.log ((N : ℝ) + 1) + (N : ℝ) * (-Real.log ε) +
        ((N : ℝ) + 1) * c * s + (N : ℝ) * (d : ℝ) * (Real.log C + L + 1) := by
  let rw : ℝ := η / (Cw * W) ^ d
  let re : ℝ := ε * Real.exp (-(c * s)) / (C * W) ^ d
  let B₁ := max 1 B
  let Mw₁ := max 1 Mw
  let Me₁ := max 1 Me
  let Aw := (N : ℝ) * (-Real.log rw)
  let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
  let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
    (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
  have hlogExact := weightedFringe_productFactors_log_exact B Mw Me rw re c s N
    hrw hrw1 hre hre1 hcs
  have hlogrw : -Real.log rw =
      -Real.log η + (d : ℝ) * (Real.log Cw + Real.log W) := by
    have htmp := weightedFringe_negLog_regular_radius d η Cw W 0 s hη
      (by linarith [hCw]) (by rw [hW]; positivity)
    simpa [rw] using htmp
  have hlogre : -Real.log re =
      -Real.log ε + c * s + (d : ℝ) * (Real.log C + Real.log W) := by
    have htmp := weightedFringe_negLog_regular_radius d ε C W c s hε
      (by linarith [hC]) (by rw [hW]; positivity)
    simpa [re] using htmp
  have hlogre' : Real.log (ε * Real.exp (-(c * s)) / (C * W) ^ d) =
      Real.log ε - c * s - (d : ℝ) * (Real.log C + Real.log W) := by
    linarith [hlogre]
  dsimp [rw, re, B₁, Mw₁, Me₁, Aw, Ae, Gfac] at hlogExact ⊢
  rw [hlogExact, hlogrw, hlogre', hW, Real.log_exp]
  push_cast
  ring

private theorem weightedFringe_pole_product_log (B Mw Me' η ε δ Cw C W c s L : ℝ)
    (d N Np : ℕ)
    (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) (hCw : 1 ≤ Cw) (hC : 1 ≤ C)
    (hW : W = Real.exp (L + 1))
    (hrw : 0 < η / (Cw * W) ^ d)
    (hrw1 : η / (Cw * W) ^ d ≤ 1)
    (hre : 0 < ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (d + Np))
    (hre1 : ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (d + Np) ≤ 1)
    (hcs : 0 ≤ c * s) :
    let rw := η / (Cw * W) ^ d
    let re := ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (d + Np)
    let B₁ := max 1 B
    let Mw₁ := max 1 Mw
    let Me₁ := max 1 Me'
    let Aw := (N : ℝ) * (-Real.log rw)
    let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
    let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
      (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
    Real.log (max 1 Gfac) =
      Real.log B₁ + Real.log Mw₁ + (N : ℝ) * (-Real.log η) +
        (N : ℝ) * (d : ℝ) * (Real.log Cw + L + 1) + Real.log Me₁ +
        (N : ℝ) * Real.log ((N : ℝ) + 1) + (N : ℝ) * (-Real.log ε) +
        ((N : ℝ) + 1) * c * s + (N : ℝ) * Np * (-Real.log δ) +
        (N : ℝ) * ((d + Np : ℕ) : ℝ) * (Real.log C + L + 1) := by
  let rw : ℝ := η / (Cw * W) ^ d
  let re : ℝ := ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (d + Np)
  let B₁ := max 1 B
  let Mw₁ := max 1 Mw
  let Me₁ := max 1 Me'
  let Aw := (N : ℝ) * (-Real.log rw)
  let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
  let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
    (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
  have hlogExact := weightedFringe_productFactors_log_exact B Mw Me' rw re c s N
    hrw hrw1 hre hre1 hcs
  have hlogrw : -Real.log rw =
      -Real.log η + (d : ℝ) * (Real.log Cw + Real.log W) := by
    have htmp := weightedFringe_negLog_regular_radius d η Cw W 0 s hη
      (by linarith [hCw]) (by rw [hW]; positivity)
    simpa [rw] using htmp
  have hlogre : -Real.log re = -Real.log ε + (Np : ℝ) * (-Real.log δ) +
      c * s + ((d + Np : ℕ) : ℝ) * (Real.log C + Real.log W) := by
    have htmp := weightedFringe_negLog_pole_radius d Np ε δ C W c s hε hδ
      (by linarith [hC]) (by rw [hW]; positivity)
    simpa [re] using htmp
  have hlogre' : Real.log
      (ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (d + Np)) =
      Real.log ε - (Np : ℝ) * (-Real.log δ) - c * s -
        ((d + Np : ℕ) : ℝ) * (Real.log C + Real.log W) := by
    linarith [hlogre]
  dsimp [rw, re, B₁, Mw₁, Me₁, Aw, Ae, Gfac] at hlogExact ⊢
  rw [hlogExact, hlogrw, hlogre', hW, Real.log_exp]
  push_cast
  ring

private theorem weightedFringe_pole_prefactor_log (M W δ Ka s L : ℝ) (Np : ℕ)
    (hM : 0 ≤ M) (hW1 : 1 ≤ W) (hW : W = Real.exp (L + 1))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hKa : 0 ≤ Ka)
    (hmargin : Real.log δ⁻¹ ≤ Ka * s) :
    Real.log (max 1 (M * W ^ Np * δ⁻¹ ^ Np)) ≤
      Real.log (max 1 M) + (Np : ℝ) * (L + 1) + (Np : ℝ) * Ka * s := by
  have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hlogδ : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg hδinv
  have hKas : 0 ≤ Ka * s := hlogδ.trans hmargin
  have hexpMargin : δ⁻¹ ≤ Real.exp (Ka * s) := by
    calc
      δ⁻¹ = Real.exp (Real.log δ⁻¹) := (Real.exp_log (inv_pos.mpr hδ)).symm
      _ ≤ Real.exp (Ka * s) := Real.exp_le_exp.mpr hmargin
  have hWpow : W ^ Np = Real.exp ((Np : ℝ) * (L + 1)) := by
    rw [hW, Real.exp_nat_mul]
  have hδpow : δ⁻¹ ^ Np ≤ Real.exp ((Np : ℝ) * (Ka * s)) := by
    calc
      δ⁻¹ ^ Np ≤ (Real.exp (Ka * s)) ^ Np := pow_le_pow_left₀ (by positivity) hexpMargin _
      _ = Real.exp ((Np : ℝ) * (Ka * s)) := by rw [← Real.exp_nat_mul]
  let M₁ := max 1 M
  let Q := Real.exp ((Np : ℝ) * (L + 1)) * Real.exp ((Np : ℝ) * (Ka * s))
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    apply one_le_mul_of_one_le_of_one_le
    · apply Real.one_le_exp_iff.mpr
      have hlogW : 0 ≤ L + 1 := by
        have := Real.log_nonneg hW1
        rw [hW, Real.log_exp] at this
        exact this
      positivity
    · exact Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) hKas)
  have hfac : M * W ^ Np * δ⁻¹ ^ Np ≤ M₁ * Q := by
    have hPW : W ^ Np * δ⁻¹ ^ Np ≤ Q := by
      dsimp [Q]
      rw [hWpow]
      exact mul_le_mul_of_nonneg_left hδpow (Real.exp_nonneg _)
    calc
      M * W ^ Np * δ⁻¹ ^ Np = M * (W ^ Np * δ⁻¹ ^ Np) := by ring
      _ ≤ M₁ * Q := mul_le_mul (le_max_right _ _) hPW
        (mul_nonneg (pow_nonneg (le_trans zero_le_one hW1) Np)
          (pow_nonneg (le_trans zero_le_one hδinv) Np))
        (by dsimp [M₁]; positivity)
  have hmax : max 1 (M * W ^ Np * δ⁻¹ ^ Np) ≤ M₁ * Q := by
    apply max_le ?_ hfac
    calc
      1 = 1 * 1 := by ring
      _ ≤ M₁ * Q := mul_le_mul (le_max_left _ _) hQ (by norm_num) (by linarith [le_max_left (1 : ℝ) M])
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
  have hlogQ : Real.log Q = (Np : ℝ) * (L + 1) + (Np : ℝ) * Ka * s := by
    dsimp [Q]
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp,
      Real.log_exp]
    ring
  have hlogM : Real.log (M₁ * Q) = Real.log M₁ + Real.log Q :=
    Real.log_mul (by dsimp [M₁]; exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hQ))
  calc
    Real.log (max 1 (M * W ^ Np * δ⁻¹ ^ Np)) ≤ Real.log (M₁ * Q) := hlog
    _ = Real.log M₁ + Real.log Q := hlogM
    _ = _ := by dsimp [M₁]; rw [hlogQ]; ring

private theorem weightedFringe_pole_product_log_affine
    (B Mw M η ε δ Cw C W c s L Ka : ℝ) (d N Np : ℕ)
    (hM : 0 ≤ M) (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hKa : 0 ≤ Ka) (hCw : 1 ≤ Cw) (hC : 1 ≤ C) (hW1 : 1 ≤ W)
    (hW : W = Real.exp (L + 1))
    (hrw : 0 < η / (Cw * W) ^ d) (hrw1 : η / (Cw * W) ^ d ≤ 1)
    (hre : 0 < ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (d + Np))
    (hre1 : ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (d + Np) ≤ 1)
    (hcs : 0 ≤ c * s) (hmargin : Real.log δ⁻¹ ≤ Ka * s) :
    let rw := η / (Cw * W) ^ d
    let re := ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (d + Np)
    let B₁ := max 1 B
    let Mw₁ := max 1 Mw
    let Me₁ := max 1 (M * W ^ Np * δ⁻¹ ^ Np)
    let Aw := (N : ℝ) * (-Real.log rw)
    let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
    let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
      (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
    let A₀ := Real.log B₁ + Real.log Mw₁ + (N : ℝ) * (-Real.log η) +
      (N : ℝ) * (d : ℝ) * (Real.log Cw + 1) + Real.log (max 1 M) +
      (N : ℝ) * Real.log ((N : ℝ) + 1) + (N : ℝ) * (-Real.log ε) +
      (N : ℝ) * ((d + Np : ℕ) : ℝ) * (Real.log C + 1) + (Np : ℝ)
    let cL := (N : ℝ) * (d : ℝ) + (N : ℝ) * ((d + Np : ℕ) : ℝ) + Np
    let cs := ((N : ℝ) + 1) * c + (Np : ℝ) * ((N : ℝ) + 1) * Ka
    Real.log (max 1 Gfac) ≤ A₀ + cL * L + cs * s := by
  let rw : ℝ := η / (Cw * W) ^ d
  let re : ℝ := ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (d + Np)
  let B₁ := max 1 B
  let Mw₁ := max 1 Mw
  let Me₁ := max 1 (M * W ^ Np * δ⁻¹ ^ Np)
  let Aw := (N : ℝ) * (-Real.log rw)
  let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
  let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
    (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
  let A₀ := Real.log B₁ + Real.log Mw₁ + (N : ℝ) * (-Real.log η) +
    (N : ℝ) * (d : ℝ) * (Real.log Cw + 1) + Real.log (max 1 M) +
    (N : ℝ) * Real.log ((N : ℝ) + 1) + (N : ℝ) * (-Real.log ε) +
    (N : ℝ) * ((d + Np : ℕ) : ℝ) * (Real.log C + 1) + (Np : ℝ)
  let cL := (N : ℝ) * (d : ℝ) + (N : ℝ) * ((d + Np : ℕ) : ℝ) + Np
  let cs := ((N : ℝ) + 1) * c + (Np : ℝ) * ((N : ℝ) + 1) * Ka
  have hlog := weightedFringe_pole_product_log B Mw
    (M * W ^ Np * δ⁻¹ ^ Np) η ε δ Cw C W c s L d N Np hη hε hδ hCw hC hW
    hrw hrw1 hre hre1 hcs
  have hmargin' : -Real.log δ ≤ Ka * s := by
    simpa only [Real.log_inv] using hmargin
  have hδcost : (N : ℝ) * (Np : ℝ) * (-Real.log δ) ≤
      (N : ℝ) * (Np : ℝ) * Ka * s := by
    calc
      (N : ℝ) * (Np : ℝ) * (-Real.log δ) ≤
          (N : ℝ) * (Np : ℝ) * (Ka * s) :=
        mul_le_mul_of_nonneg_left hmargin' (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (N : ℝ) * (Np : ℝ) * Ka * s := by ring
  have hpref := weightedFringe_pole_prefactor_log M W δ Ka s L Np
    hM hW1 hW hδ hδ1 hKa hmargin
  dsimp [rw, re, B₁, Mw₁, Me₁, Aw, Ae, Gfac] at hlog ⊢
  rw [hlog]
  nlinarith [hpref, hδcost]

private theorem weightedFringe_regular_product_log_affine
    (B Mw Me η ε Cw C W c s L : ℝ) (d N : ℕ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hCw : 1 ≤ Cw) (hC : 1 ≤ C)
    (hW : W = Real.exp (L + 1))
    (hrw : 0 < η / (Cw * W) ^ d) (hrw1 : η / (Cw * W) ^ d ≤ 1)
    (hre : 0 < ε * Real.exp (-(c * s)) / (C * W) ^ d)
    (hre1 : ε * Real.exp (-(c * s)) / (C * W) ^ d ≤ 1)
    (hcs : 0 ≤ c * s) :
    let rw := η / (Cw * W) ^ d
    let re := ε * Real.exp (-(c * s)) / (C * W) ^ d
    let B₁ := max 1 B
    let Mw₁ := max 1 Mw
    let Me₁ := max 1 Me
    let Aw := (N : ℝ) * (-Real.log rw)
    let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
    let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
      (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
    let A₀ := Real.log B₁ + Real.log Mw₁ + (N : ℝ) * (-Real.log η) +
      (N : ℝ) * (d : ℝ) * (Real.log Cw + 1) + Real.log Me₁ +
      (N : ℝ) * Real.log ((N : ℝ) + 1) + (N : ℝ) * (-Real.log ε) +
      (N : ℝ) * (d : ℝ) * (Real.log C + 1)
    let cL := 2 * (N : ℝ) * (d : ℝ)
    let cs := ((N : ℝ) + 1) * c
    Real.log (max 1 Gfac) ≤ A₀ + cL * L + cs * s := by
  let rw : ℝ := η / (Cw * W) ^ d
  let re : ℝ := ε * Real.exp (-(c * s)) / (C * W) ^ d
  let B₁ := max 1 B
  let Mw₁ := max 1 Mw
  let Me₁ := max 1 Me
  let Aw := (N : ℝ) * (-Real.log rw)
  let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
  let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
    (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
  let A₀ := Real.log B₁ + Real.log Mw₁ + (N : ℝ) * (-Real.log η) +
    (N : ℝ) * (d : ℝ) * (Real.log Cw + 1) + Real.log Me₁ +
    (N : ℝ) * Real.log ((N : ℝ) + 1) + (N : ℝ) * (-Real.log ε) +
    (N : ℝ) * (d : ℝ) * (Real.log C + 1)
  let cL := 2 * (N : ℝ) * (d : ℝ)
  let cs := ((N : ℝ) + 1) * c
  have hlog := weightedFringe_regular_product_log B Mw Me η ε Cw C W c s L d N
    hη hη1 hε hε1 hCw hC hW
    hrw hrw1 hre hre1 hcs
  dsimp [rw, re, B₁, Mw₁, Me₁, Aw, Ae, Gfac, A₀, cL, cs] at hlog ⊢
  rw [hlog]
  nlinarith

private theorem weightedFringe_affine_absorb (A cL cs P : ℝ) (hP : 0 < P)
    (hcs : 0 ≤ cs) :
    ∃ T₀ K₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ K₀ ∧
      ∀ L s sidePower : ℝ, T₀ ≤ L → sidePower ≤ 4 → 0 ≤ s →
        Real.exp L / (P * Real.rpow L (sidePower + 1)) ≤ s →
        A + cL * L + cs * s + Real.log 3 ≤ K₀ * s := by
  obtain ⟨T₀, K₁, hT₀, hK₁, habsorb⟩ :=
    Hilbert16.OneRateLayers.exists_log_absorb (A + Real.log 3) cL P hP
  refine ⟨T₀, K₁ + cs, hT₀, add_nonneg hK₁ hcs, ?_⟩
  intro L s sidePower hL hside hs hbuffer
  have hlin := habsorb L s sidePower hL hside hbuffer
  have hscale := mul_le_mul_of_nonneg_left hs hK₁
  nlinarith [hlin, hscale]

private theorem weightedFringe_finish_envelope {z : ℂ} {Gfac A cL cs L s K₀ : ℝ}
    (henv : Real.log (max 1 Gfac) ≤ A + cL * L + cs * s)
    (habs : A + cL * L + cs * s + Real.log 3 ≤ K₀ * s)
    (hjet : logPlusNorm z ≤ Real.log (max 1 Gfac) + Real.log 3) :
    logPlusNorm z ≤ K₀ * s := by
  linarith

private theorem weightedFringe_geometry_ready {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (hm : 0 < m) :
    ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).domain →
        H₀.Ready (T.test i).path z.re →
        (T.test i).geometry.error.value z.re ≤ 1 ∧
        ∀ l : Fin m, j < l →
          0 ≤ (T.test i).path.referenceLog j z.re - (T.test i).path.referenceLog l z.re := by
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u ≥ U, T.geometry_error.value u ≤ 1 := by
    exact Filter.mem_atTop_sets.mp
      (T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let last : Fin m := ⟨m - 1, by omega⟩
  let H₀ : RateThreshold m :=
    ⟨(.logarithm last, Real.exp U) :: allGapComparisons m 0⟩
  refine ⟨H₀, ?_, ?_⟩
  · intro e he
    simp only [H₀, List.mem_cons] at he
    rcases he with he | he
    · cases he
      obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨a, b', hab, rfl⟩ := mem_allGapComparisons.mp he
      obtain ⟨t, ht, hte⟩ := T.gap_comparisons a b' hab
      exact ⟨t, ht, by simpa [gapExpression] using hte.symm⟩
  · intro i sign j z hz hready
    have hstart : (T.test i).path.start < z.re := by
      have hzstart := hz.1
      rw [(T.test i).geometry.common_start] at hzstart
      exact lt_of_le_of_lt (T.test i).geometry.path_start hzstart
    have hlast : (T.test i).path.smallestNode = last := by
      apply Fin.ext
      have h := (T.test i).path.smallest_last
      simp only [last]
      omega
    have hUle : U ≤ z.re := by
      have hcomp := hready (.logarithm last, Real.exp U) (by simp [H₀])
      change Real.exp U ≤ (T.test i).path.referenceLog last z.re at hcomp
      rw [← hlast, (T.test i).path.smallest_log z.re hstart] at hcomp
      exact (Real.exp_le_exp.mp hcomp)
    refine ⟨(T.geometry_error_le_of_mem_room hz).trans (hU z.re hUle), ?_⟩
    intro l hjl
    have hcomp := hready (gapExpression j l, 0) (by
      simp only [H₀, List.mem_cons]
      exact Or.inr (mem_allGapComparisons.mpr ⟨j, l, hjl, rfl⟩))
    simpa [gapExpression, RateExpression.eval] using hcomp

private theorem weightedFringe_labelComponents {l : Bool × PacketLabel m}
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hband : l.2.1.val < m) (heq : l = (sign, ⟨j.castSucc, α⟩)) :
    sign = l.1 ∧ j = ⟨l.2.1.val, hband⟩ ∧ HEq α l.2.2 := by
  let j₀ : Fin m := ⟨l.2.1.val, hband⟩
  let α₀ : Space j₀.val := l.2.2
  have hlabel : l = (l.1, ⟨j₀.castSucc, α₀⟩) := by
    apply Prod.ext rfl
    apply Sigma.ext
    · exact Fin.ext rfl
    · rfl
  have hpair : (l.1, (⟨j₀.castSucc, α₀⟩ : PacketLabel m)) =
      (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) := hlabel.symm.trans heq
  have hsig : (⟨j₀.castSucc, α₀⟩ : PacketLabel m) = ⟨j.castSucc, α⟩ :=
    congrArg Prod.snd hpair
  have hindex := (Sigma.mk.inj_iff.mp hsig).1
  have hj : j = j₀ := by
    apply Fin.ext
    simpa [j₀] using congrArg Fin.val hindex.symm
  have hα : HEq α l.2.2 := (Sigma.mk.inj_iff.mp hsig).2.symm
  exact ⟨(congrArg Prod.fst hpair).symm, hj, hα⟩

private theorem weightedFringe_chartComparison_mem {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {e : RateExpression m × ℝ}
    (he : ChartComparison e) :
    ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  rcases he with ⟨j, hj⟩ | ⟨j, l, hjl, hj⟩
  · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, hj.trans hte.symm⟩
  · obtain ⟨t, ht, hte⟩ := T.gap_comparisons j l hjl
    exact ⟨t, ht, by simpa [gapExpression] using hj.trans hte.symm⟩

private theorem weightedFringe_isOpen_binAnnulus (X : MixedWeightedChart word A) (p : ℤ) :
    IsOpen (X.binAnnulus p) := by
  let U : Set (ComplexSpace (n + k)) := {x | complexOrdinaryPart x ∈ X.extension.domain}
  have hOrd : Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
    continuous_pi fun j => continuous_apply (Fin.castAdd k j)
  have hU : IsOpen U := X.extension.domain_open.preimage hOrd
  have hscale : ContinuousOn
      (fun x : ComplexSpace (n + k) => flagScales X.extension x X.binNode) U :=
    (weightedFringe_analyticOnNhd_flagScales X.extension X.binNode).continuousOn
  have hcont : ContinuousOn (fun x => binModulus X.extension X.binNode x) U := by
    change ContinuousOn (fun x => ‖flagScales X.extension x X.binNode‖) U
    exact hscale.norm
  change IsOpen (U ∩ {x | binModulus X.extension X.binNode x ∈ binOpen p})
  exact hcont.isOpen_inter_preimage hU isOpen_Ioo

private theorem weightedFringe_annulus_ball (X : MixedWeightedChart word A) (p : ℤ)
    {x₀ : ComplexSpace (n + k)} (hx₀ : x₀ ∈ X.binAnnulus p) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball x₀ r, x ∈ X.binAnnulus p := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (weightedFringe_isOpen_binAnnulus X p) x₀ hx₀
  exact ⟨r, hr, hball⟩

private theorem weightedFringe_restrictBall_extract_domain
    {E : FlagChartExtension D} (P : FlagPresentation E) (ρ : ℝ) (hρ : 0 < ρ)
    (j : ℕ) {x : ComplexSpace (n + k)}
    (hx : x ∈ (P.restrictBall ρ hρ).extractDomain j) :
    x ∈ P.extractDomain j := by
  change complexOrdinaryPart x ∈ P.ordinaryDomain ∩ Metric.ball (complexify b) ρ ∧
    P.pointAt j x ∈ P.room ∩ {y | y.2 ∈ Metric.ball (complexify b) ρ} at hx
  exact ⟨hx.1.1, hx.2.1⟩

private theorem weightedFringe_restrictBall_extract_eq
    {E : FlagChartExtension D} (P : FlagPresentation E) (ρ : ℝ) (hρ : 0 < ρ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) :
    (P.restrictBall ρ hρ).extract j hj α = P.extract j hj α := rfl

private theorem weightedFringe_pole_extract_jets
    (X : MixedWeightedChart word A) (j : Fin m) (α : Space j.val)
    (hjlead : X.lead < j) (hjbin : j ≤ X.binNode)
    (hν : 0 ≤ X.charge α) (p : ℤ) (x₀ : ComplexSpace (n + k))
    (hx : x₀ ∈ (X.rawPres (X.charge α) hν false p).extractDomain j.val)
    (hbin : binModulus X.extension X.binNode x₀ ∈ binRange p)
    (W s delta : ℝ) (hW : 1 ≤ W) (hs : 0 ≤ s) (hdelta : 0 < delta)
    (hdelta1 : delta ≤ 1)
    (hscales : ∀ l, j.val ≤ l.val → ‖flagScales X.baseExtension x₀ l‖ ≤ W)
    (hreal : ∀ l, j.val ≤ l.val → |(flagScales X.baseExtension x₀ l).re| ≤ s)
    (hreg : (X.poleRatio (X.charge α) hν).Regular
      ((X.basePres (X.charge α) hν).pointAt j.val x₀))
    (hsector : poleRatioSector (X.poleInverseRadius (X.charge α) hν)
      ((X.poleRatio (X.charge α) hν).value
        ((X.basePres (X.charge α) hν).pointAt j.val x₀)))
    (hsep : (X.poleLattices (X.charge α) hν j.val).Separated
      ((X.poleRatio (X.charge α) hν).value
        ((X.basePres (X.charge α) hν).pointAt j.val x₀)) delta)
    (Nw : ℕ) :
    ∃ C₀ ε₀ M c : ℝ, ∃ Np : ℕ,
      1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧
      ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ Nw →
        ‖complexIndependentJet v
            ((X.rawPres (X.charge α) hν false p).extract j.val j.isLt.le α) x₀‖ ≤
          M * W ^ Np * delta⁻¹ ^ Np * Real.exp (c * s) *
            (((Nw : ℝ) + 1) / min 1 (poleCauchyRadius m Np C₀ ε₀ c W s delta)) ^ Nw := by
  let P := X.pres (X.charge α) hν false p
  obtain ⟨C₀, ε₀, M, c, Np, hC₀, hε₀, hM, hc, hball⟩ :=
    X.prefix_pole_ball j α hjlead hjbin hν
  have hrestricted : x₀ ∈ (P.restrictBall X.radius X.radius_pos).extractDomain j.val := by
    exact hx
  obtain ⟨hana₀, hbnd₀⟩ := hball p W s delta hW hs hdelta hdelta1 x₀ hrestricted
    hbin hscales hreal hreg hsector hsep
  let R₀ := poleCauchyRadius m Np C₀ ε₀ c W s delta
  have hR₀ : 0 < R₀ := by
    dsimp [R₀, poleCauchyRadius]
    positivity
  let R := min 1 R₀
  have hR : 0 < R := lt_min one_pos hR₀
  have hR1 : R ≤ 1 := min_le_left _ _
  have hRR₀ : R ≤ R₀ := min_le_right _ _
  have hana : AnalyticOnNhd ℂ (P.extract j.val j.isLt.le α) (Metric.ball x₀ R) := by
    exact hana₀.mono (Metric.ball_subset_ball hRR₀)
  have hbnd : ∀ y ∈ Metric.ball x₀ R,
      ‖P.extract j.val j.isLt.le α y‖ ≤ M * W ^ Np * delta⁻¹ ^ Np * Real.exp (c * s) := by
    intro y hy
    exact hbnd₀ y (Metric.ball_subset_ball hRR₀ hy)
  have hM' : 0 ≤ M * W ^ Np * delta⁻¹ ^ Np * Real.exp (c * s) := by
    positivity
  have hjet := weightedFringe_cauchy_jet_bound hana hbnd hM' hR hR1 Nw
  refine ⟨C₀, ε₀, M, c, Np, hC₀, hε₀, hM, hc, ?_⟩
  intro v hv
  have hjetv := hjet v hv
  have hfun : (X.rawPres (X.charge α) hν false p).extract j.val j.isLt.le α =
      P.extract j.val j.isLt.le α := rfl
  calc
    ‖complexIndependentJet v ((X.rawPres (X.charge α) hν false p).extract j.val j.isLt.le α) x₀‖ =
        ‖complexIndependentJet v (P.extract j.val j.isLt.le α) x₀‖ := by rw [hfun]
    _ ≤ _ := by simpa [R] using hjetv

private theorem weightedFringe_regular_extract_jets
    (X : MixedWeightedChart word A) (j : Fin m) (α : Space j.val)
    (hjbin : X.binNode.val < j.val) (hjlimit : j.val < X.binLimit)
    (hν : 0 ≤ X.charge α) (p : ℤ) (x₀ : ComplexSpace (n + k))
    (hx : x₀ ∈ (X.rawPres (X.charge α) hν true p).extractDomain j.val)
    (hbin : binModulus X.extension X.binNode x₀ ∈ binRange p)
    (W s : ℝ) (hW : 1 ≤ W) (hs : 0 ≤ s)
    (hscales : ∀ l, j.val ≤ l.val → ‖flagScales X.baseExtension x₀ l‖ ≤ W)
    (hreal : ∀ l, j.val ≤ l.val → |(flagScales X.baseExtension x₀ l).re| ≤ s)
    (Nw : ℕ) :
    ∃ C₀ ε₀ M c : ℝ,
      1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧
      ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ Nw →
        ‖complexIndependentJet v
          ((X.rawPres (X.charge α) hν true p).extract j.val j.isLt.le α) x₀‖ ≤
        M * Real.exp (c * s) *
          (((Nw : ℝ) + 1) /
            min 1 (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ^ Nw := by
  let P := X.pres (X.charge α) hν true p
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ :=
    X.prefix_ball j α hjbin hjlimit hν
  have hstage : bandStage X.binNode j.val = true := by
    simp [bandStage]
    omega
  simp [hstage] at hball
  have hrestricted : x₀ ∈ (P.restrictBall X.radius X.radius_pos).extractDomain j.val := by
    exact hx
  obtain ⟨hana₀, hbnd₀⟩ := hball p W s hW hs x₀ hrestricted hbin hscales hreal
  let R₀ := ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)
  have hR₀ : 0 < R₀ := by
    dsimp [R₀]
    positivity
  let R := min 1 R₀
  have hR : 0 < R := lt_min one_pos hR₀
  have hR1 : R ≤ 1 := min_le_left _ _
  have hRR₀ : R ≤ R₀ := min_le_right _ _
  have hana : AnalyticOnNhd ℂ (P.extract j.val j.isLt.le α) (Metric.ball x₀ R) := by
    simpa [P, MixedWeightedChart.pres, MixedWeightedChart.charge] using
      hana₀.mono (Metric.ball_subset_ball hRR₀)
  have hbnd : ∀ y ∈ Metric.ball x₀ R,
      ‖P.extract j.val j.isLt.le α y‖ ≤ M * Real.exp (c * s) := by
    intro y hy
    simpa [P, MixedWeightedChart.pres, MixedWeightedChart.charge] using
      hbnd₀ y (Metric.ball_subset_ball hRR₀ hy)
  have hM' : 0 ≤ M * Real.exp (c * s) := by positivity
  have hjet := weightedFringe_cauchy_jet_bound hana hbnd hM' hR hR1 Nw
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, ?_⟩
  intro v hv
  have hjetv := hjet v hv
  have hfun : (X.rawPres (X.charge α) hν true p).extract j.val j.isLt.le α =
      P.extract j.val j.isLt.le α := rfl
  calc
    ‖complexIndependentJet v
        ((X.rawPres (X.charge α) hν true p).extract j.val j.isLt.le α) x₀‖ =
      ‖complexIndependentJet v (P.extract j.val j.isLt.le α) x₀‖ := by rw [hfun]
    _ ≤ _ := by simpa [R] using hjetv

private theorem weightedFringe_regular_extract_bundle
    (X : MixedWeightedChart word A) (j : Fin m) (α : Space j.val)
    (hjbin : X.binNode.val < j.val) (hjlimit : j.val < X.binLimit)
    (hν : 0 ≤ X.charge α) (x₀ : ComplexSpace (n + k))
    (bins : Finset ℤ)
    (hx : ∀ q ∈ bins, x₀ ∈ (X.rawPres (X.charge α) hν true q).extractDomain j.val)
    (hbin : ∀ q ∈ bins, binModulus X.extension X.binNode x₀ ∈ binRange q)
    (W s : ℝ) (hW : 1 ≤ W) (hs : 0 ≤ s)
    (hscales : ∀ l, j.val ≤ l.val → ‖flagScales X.baseExtension x₀ l‖ ≤ W)
    (hreal : ∀ l, j.val ≤ l.val → |(flagScales X.baseExtension x₀ l).re| ≤ s)
    (N : ℕ) :
    ∃ C ε M c r : ℝ,
      1 ≤ C ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ M ∧ 0 ≤ c ∧ 0 < r ∧ r ≤ 1 ∧
      r = ε * Real.exp (-(c * s)) / (C * W) ^ (m + 1) ∧
      (∀ q ∈ bins, AnalyticOnNhd ℂ
        ((X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α)
        (Metric.ball x₀ r)) ∧
      (∀ q ∈ bins, ∀ y ∈ Metric.ball x₀ r,
        ‖(X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α y‖ ≤
          M * Real.exp (c * s)) ∧
      (∀ q ∈ bins, ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α)
        (Metric.ball x₀ r)) ∧
      ∀ q ∈ bins, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
        ‖complexIndependentJet v
          ((X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α) x₀‖ ≤
            M * Real.exp (c * s) * (((N : ℝ) + 1) / r) ^ N := by
  let P (q : ℤ) := X.pres (X.charge α) hν true q
  obtain ⟨C, ε₀, M, c, hC, hε₀, hM, hc, hball⟩ :=
    X.prefix_ball j α hjbin hjlimit hν
  let ε : ℝ := min 1 ε₀
  let r : ℝ := ε * Real.exp (-(c * s)) / (C * W) ^ (m + 1)
  have hε : 0 < ε := lt_min one_pos hε₀
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    have hdenpos : 0 < (C * W) ^ (m + 1) := by positivity
    have hpow : 1 ≤ (C * W) ^ (m + 1) := by
      apply one_le_pow₀
      exact one_le_mul_of_one_le_of_one_le hC hW
    have hexp : Real.exp (-(c * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hc hs)
    apply (div_le_one₀ hdenpos).2
    calc
      ε * Real.exp (-(c * s)) ≤ ε * 1 := mul_le_mul_of_nonneg_left hexp hε.le
      _ ≤ 1 := by simpa using hε1
      _ ≤ (C * W) ^ (m + 1) := hpow
  have hR₀ : 0 < ε₀ * Real.exp (-(c * s)) / (C * W) ^ (m + 1) := by
    positivity
  have hrR₀ : r ≤ ε₀ * Real.exp (-(c * s)) / (C * W) ^ (m + 1) := by
    dsimp [r, ε]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _))
      (pow_nonneg (mul_nonneg (le_trans zero_le_one hC) (le_trans zero_le_one hW)) _)
  have hRpos : 0 < C * W := mul_pos (lt_of_lt_of_le zero_lt_one hC)
    (lt_of_lt_of_le zero_lt_one hW)
  have hRpow : 0 < (C * W) ^ (m + 1) := pow_pos hRpos _
  have hdata : ∀ q ∈ bins,
      AnalyticOnNhd ℂ ((P q).extract j.val j.isLt.le α) (Metric.ball x₀ r) ∧
      (∀ y ∈ Metric.ball x₀ r, ‖(P q).extract j.val j.isLt.le α y‖ ≤ M * Real.exp (c * s)) := by
    intro q hq
    have hstage : bandStage X.binNode j.val = true := by
      simp [bandStage]
      omega
    rw [hstage] at hball
    have hball' := hball q W s hW hs x₀ (hx q hq) (hbin q hq) hscales hreal
    have hana₀ := hball'.1
    have hbnd₀ := hball'.2
    have hballAnalytic : AnalyticOnNhd ℂ
        ((P q).extract j.val j.isLt.le α) (Metric.ball x₀ r) :=
      hana₀.mono (Metric.ball_subset_ball hrR₀)
    have hballBound : ∀ y ∈ Metric.ball x₀ r,
        ‖(P q).extract j.val j.isLt.le α y‖ ≤ M * Real.exp (c * s) :=
      fun y hy => hbnd₀ y (Metric.ball_subset_ball hrR₀ hy)
    exact ⟨hballAnalytic, hballBound⟩
  have hjet : ∀ q ∈ bins, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v ((P q).extract j.val j.isLt.le α) x₀‖ ≤
        M * Real.exp (c * s) * (((N : ℝ) + 1) / r) ^ N := by
    intro q hq v hv
    have ⟨hana, hbnd⟩ := hdata q hq
    have hMe : 0 ≤ M * Real.exp (c * s) := by positivity
    have hjet := weightedFringe_cauchy_jet_bound hana hbnd hMe hr hr1 N
    exact hjet v hv
  refine ⟨C, ε, M, c, r, hC, hε, hε1, hM, hc, hr, hr1, rfl, ?_, ?_, ?_, hjet⟩
  · intro q hq
    exact (hdata q hq).1
  · intro q hq y hy
    exact (hdata q hq).2 y hy
  · intro q hq
    exact ((hdata q hq).1.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace

private theorem weightedFringe_pole_extract_bundle
    (X : MixedWeightedChart word A) (j : Fin m) (α : Space j.val)
    (hjlead : X.lead < j) (hjbin : j ≤ X.binNode)
    (hν : 0 ≤ X.charge α) (x₀ : ComplexSpace (n + k))
    (bins : Finset ℤ)
    (hx : ∀ q ∈ bins, x₀ ∈ (X.rawPres (X.charge α) hν false q).extractDomain j.val)
    (hbin : ∀ q ∈ bins, binModulus X.extension X.binNode x₀ ∈ binRange q)
    (W s δ : ℝ) (hW : 1 ≤ W) (hs : 0 ≤ s) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hscales : ∀ l, j.val ≤ l.val → ‖flagScales X.baseExtension x₀ l‖ ≤ W)
    (hreal : ∀ l, j.val ≤ l.val → |(flagScales X.baseExtension x₀ l).re| ≤ s)
    (hreg : (X.poleRatio (X.charge α) hν).Regular
      ((X.basePres (X.charge α) hν).pointAt j.val x₀))
    (hsector : poleRatioSector (X.poleInverseRadius (X.charge α) hν)
      ((X.poleRatio (X.charge α) hν).value
        ((X.basePres (X.charge α) hν).pointAt j.val x₀)))
    (hsep : (X.poleLattices (X.charge α) hν j.val).Separated
      ((X.poleRatio (X.charge α) hν).value
        ((X.basePres (X.charge α) hν).pointAt j.val x₀)) δ)
    (N : ℕ) :
    ∃ C ε M c : ℝ, ∃ Np : ℕ, ∃ r : ℝ,
      1 ≤ C ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ M ∧ 0 ≤ c ∧ 0 < r ∧ r ≤ 1 ∧
      r = ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (m + 1 + Np) ∧
      (∀ q ∈ bins, AnalyticOnNhd ℂ
        ((X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α)
        (Metric.ball x₀ r)) ∧
      (∀ q ∈ bins, ∀ y ∈ Metric.ball x₀ r,
        ‖(X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α y‖ ≤
          M * W ^ Np * δ⁻¹ ^ Np * Real.exp (c * s)) ∧
      (∀ q ∈ bins, ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α)
        (Metric.ball x₀ r)) ∧
      ∀ q ∈ bins, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
        ‖complexIndependentJet v
          ((X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α) x₀‖ ≤
            M * W ^ Np * δ⁻¹ ^ Np * Real.exp (c * s) * (((N : ℝ) + 1) / r) ^ N := by
  let P (q : ℤ) := X.pres (X.charge α) hν false q
  obtain ⟨C, ε₀, M, c, Np, hC, hε₀, hM, hc, hball⟩ :=
    X.prefix_pole_ball j α hjlead hjbin hν
  let ε : ℝ := min 1 ε₀
  let r : ℝ := ε * δ ^ Np * Real.exp (-(c * s)) / (C * W) ^ (m + 1 + Np)
  have hε : 0 < ε := lt_min one_pos hε₀
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hr : 0 < r := by dsimp [r]; positivity
  have hbase1 : 1 ≤ C * W := one_le_mul_of_one_le_of_one_le hC hW
  have hpow : 1 ≤ (C * W) ^ (m + 1 + Np) := one_le_pow₀ hbase1
  have hexp : Real.exp (-(c * s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hc hs)
  have hr1 : r ≤ 1 := by
    dsimp [r]
    apply (div_le_one₀ (by positivity)).2
    have hδpow : δ ^ Np ≤ 1 := pow_le_one₀ (by positivity) hδ1
    calc
      ε * δ ^ Np * Real.exp (-(c * s)) ≤ ε * 1 * Real.exp (-(c * s)) := by
        gcongr
      _ ≤ ε * 1 * 1 := by gcongr
      _ ≤ 1 := by nlinarith [hε1]
      _ ≤ (C * W) ^ (m + 1 + Np) := hpow
  have hR₀ : 0 < poleCauchyRadius m Np C ε₀ c W s δ := by
    dsimp [poleCauchyRadius]
    positivity
  have hrR₀ : r ≤ poleCauchyRadius m Np C ε₀ c W s δ := by
    dsimp [r, ε, poleCauchyRadius]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hδ.le _))
        (Real.exp_nonneg _))
      (pow_nonneg (le_of_lt (mul_pos (lt_of_lt_of_le zero_lt_one hC)
        (lt_of_lt_of_le zero_lt_one hW))) _)
  have hdata : ∀ q ∈ bins,
      AnalyticOnNhd ℂ ((P q).extract j.val j.isLt.le α) (Metric.ball x₀ r) ∧
      (∀ y ∈ Metric.ball x₀ r,
        ‖(P q).extract j.val j.isLt.le α y‖ ≤
          M * W ^ Np * δ⁻¹ ^ Np * Real.exp (c * s)) := by
    intro q hq
    have hxq := hx q hq
    have hball' := hball q W s δ hW hs hδ hδ1 x₀ hxq (hbin q hq) hscales hreal hreg hsector hsep
    have hana₀ := hball'.1
    have hbnd₀ := hball'.2
    have hana := hana₀.mono (Metric.ball_subset_ball hrR₀)
    have hbnd : ∀ y ∈ Metric.ball x₀ r,
        ‖(P q).extract j.val j.isLt.le α y‖ ≤
          M * W ^ Np * δ⁻¹ ^ Np * Real.exp (c * s) :=
      fun y hy => hbnd₀ y (Metric.ball_subset_ball hrR₀ hy)
    exact ⟨hana, hbnd⟩
  have hjet : ∀ q ∈ bins, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v ((P q).extract j.val j.isLt.le α) x₀‖ ≤
        M * W ^ Np * δ⁻¹ ^ Np * Real.exp (c * s) * (((N : ℝ) + 1) / r) ^ N := by
    intro q hq v hv
    have ⟨hana, hbnd⟩ := hdata q hq
    have hbound : 0 ≤ M * W ^ Np * δ⁻¹ ^ Np * Real.exp (c * s) := by positivity
    have hjet := weightedFringe_cauchy_jet_bound hana hbnd hbound hr hr1 N
    exact hjet v hv
  refine ⟨C, ε, M, c, Np, r, hC, hε, hε1, hM, hc, hr, hr1, rfl,
    ?_, ?_, ?_, hjet⟩
  · intro q hq
    exact (hdata q hq).1
  · intro q hq y hy
    exact (hdata q hq).2 y hy
  · intro q hq
    exact ((hdata q hq).1.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace

private theorem weightedFringe_weight_contDiffOn (X : MixedWeightedChart word A) (p : ℤ)
    {U : Set (ComplexSpace (n + k))} {g : ComplexSpace (n + k) → ℂ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hmod : ∀ x ∈ U, binModulus X.extension X.binNode x = Real.exp (g x).re) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight p x : ℂ)) U := by
  have hreal : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn hg
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Real.exp (g x).re) U :=
    Real.contDiff_exp.comp_contDiffOn hreal
  have hbin : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => binWeight p (Real.exp (g x).re)) U := by
    apply (contDiffOn_binWeight p).comp hexp
    intro x hx
    exact Real.exp_pos _
  have hofReal : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ((binWeight p (Real.exp (g x).re) : ℝ) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hbin
  apply hofReal.congr
  intro x hx
  simp [MixedWeightedChart.weight, hmod x hx]

private theorem weightedFringe_weightJets_uniform (X : MixedWeightedChart word A)
    (p : ℤ) (N : ℕ) {x₀ : ComplexSpace (n + k)} {r : ℝ}
    {g : ComplexSpace (n + k) → ℂ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hg : AnalyticOnNhd ℂ g (Metric.ball x₀ r))
    (hmod : ∀ x ∈ Metric.ball x₀ r,
      binModulus X.extension X.binNode x = Real.exp (g x).re)
    (hosc : ∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ M / r ^ N := by
  classical
  let S := weightedFringeWords (n := n) (k := k) (N := N)
  let c : List (ComplexDerivativeSlot (n + k)) → ℝ := fun v => Classical.choose (X.weight_jet_bound v)
  let M : ℝ := 1 + S.sum c
  have hc : ∀ v, 0 ≤ c v := fun v => (Classical.choose_spec (X.weight_jet_bound v)).1
  have hsumNonneg : 0 ≤ S.sum c := Finset.sum_nonneg fun v hv => hc v
  have hM : 0 ≤ M := by
    dsimp [M]
    linarith
  refine ⟨M, hM, ?_⟩
  intro v hv
  have hvS : v ∈ S := weightedFringe_mem_words hv
  have hCs : c v ≤ S.sum c :=
    Finset.single_le_sum (f := c) (fun q _ => hc q) hvS
  have hCbound : c v ≤ M := by dsimp [M]; linarith
  have hdata := Classical.choose_spec (X.weight_jet_bound v)
  have hjet := hdata.2 p x₀ r g hr hr1 hg hmod hosc
  have hvpow : r ^ N ≤ r ^ v.length :=
    pow_le_pow_of_le_one (by positivity) hr1 hv
  have hinv : (r ^ v.length)⁻¹ ≤ (r ^ N)⁻¹ :=
    (inv_le_inv₀ (pow_pos hr v.length) (pow_pos hr N)).2 hvpow
  calc
    ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ c v / r ^ v.length := hjet
    _ ≤ M / r ^ v.length := div_le_div_of_nonneg_right hCbound (pow_nonneg hr.le _)
    _ = M * (r ^ v.length)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ M * (r ^ N)⁻¹ := mul_le_mul_of_nonneg_left hinv hM
    _ = M / r ^ N := by rw [div_eq_mul_inv]

private theorem weightedFringe_weightJets_uniform_allBins (X : MixedWeightedChart word A)
    (N : ℕ) {x₀ : ComplexSpace (n + k)} {r : ℝ}
    {g : ComplexSpace (n + k) → ℂ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hg : AnalyticOnNhd ℂ g (Metric.ball x₀ r))
    (hmod : ∀ x ∈ Metric.ball x₀ r,
      binModulus X.extension X.binNode x = Real.exp (g x).re)
    (hosc : ∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)),
      v.length ≤ N →
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ M / r ^ N := by
  classical
  let S := weightedFringeWords (n := n) (k := k) (N := N)
  let c : List (ComplexDerivativeSlot (n + k)) → ℝ := fun v =>
    Classical.choose (X.weight_jet_bound v)
  let M : ℝ := 1 + S.sum c
  have hc : ∀ v, 0 ≤ c v := fun v => (Classical.choose_spec (X.weight_jet_bound v)).1
  have hsumNonneg : 0 ≤ S.sum c := Finset.sum_nonneg fun v hv => hc v
  have hM : 0 ≤ M := by dsimp [M]; linarith
  refine ⟨M, hM, ?_⟩
  intro p v hv
  have hvS : v ∈ S := weightedFringe_mem_words hv
  have hCs : c v ≤ S.sum c :=
    Finset.single_le_sum (f := c) (fun q _ => hc q) hvS
  have hCbound : c v ≤ M := by dsimp [M]; linarith
  have hdata := Classical.choose_spec (X.weight_jet_bound v)
  have hjet := hdata.2 p x₀ r g hr hr1 hg hmod hosc
  have hvpow : r ^ N ≤ r ^ v.length :=
    pow_le_pow_of_le_one (by positivity) hr1 hv
  have hinv : (r ^ v.length)⁻¹ ≤ (r ^ N)⁻¹ :=
    (inv_le_inv₀ (pow_pos hr v.length) (pow_pos hr N)).2 hvpow
  calc
    ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ c v / r ^ v.length := hjet
    _ ≤ M / r ^ v.length := div_le_div_of_nonneg_right hCbound (pow_nonneg hr.le _)
    _ = M * (r ^ v.length)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ M * (r ^ N)⁻¹ := mul_le_mul_of_nonneg_left hinv hM
    _ = M / r ^ N := by rw [div_eq_mul_inv]

private def weightedFringe_weightJetConstant (X : MixedWeightedChart word A) (N : ℕ) : ℝ :=
  let S := weightedFringeWords (n := n) (k := k) (N := N)
  let c : List (ComplexDerivativeSlot (n + k)) → ℝ := fun v =>
    Classical.choose (X.weight_jet_bound v)
  1 + S.sum c

private theorem weightedFringe_weightJets_uniform_fixed (X : MixedWeightedChart word A)
    (N : ℕ) {x₀ : ComplexSpace (n + k)} {r : ℝ}
    {g : ComplexSpace (n + k) → ℂ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hg : AnalyticOnNhd ℂ g (Metric.ball x₀ r))
    (hmod : ∀ x ∈ Metric.ball x₀ r,
      binModulus X.extension X.binNode x = Real.exp (g x).re)
    (hosc : ∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) :
    0 ≤ weightedFringe_weightJetConstant X N ∧
    ∀ p : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤
        weightedFringe_weightJetConstant X N / r ^ N := by
  classical
  let S := weightedFringeWords (n := n) (k := k) (N := N)
  let c : List (ComplexDerivativeSlot (n + k)) → ℝ := fun v =>
    Classical.choose (X.weight_jet_bound v)
  let M := 1 + S.sum c
  have hc : ∀ v, 0 ≤ c v := fun v => (Classical.choose_spec (X.weight_jet_bound v)).1
  have hsum : 0 ≤ S.sum c := Finset.sum_nonneg fun v hv => hc v
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hEq : M = weightedFringe_weightJetConstant X N := by
    rfl
  refine ⟨by rw [← hEq]; exact hM, ?_⟩
  intro p v hv
  have hvS : v ∈ S := weightedFringe_mem_words hv
  have hCs : c v ≤ S.sum c :=
    Finset.single_le_sum (f := c) (fun q _ => hc q) hvS
  have hC : c v ≤ M := by dsimp [M]; linarith
  have hData := Classical.choose_spec (X.weight_jet_bound v)
  have hjet := hData.2 p x₀ r g hr hr1 hg hmod hosc
  have hvpow : r ^ N ≤ r ^ v.length := pow_le_pow_of_le_one (by positivity) hr1 hv
  have hinv : (r ^ v.length)⁻¹ ≤ (r ^ N)⁻¹ :=
    (inv_le_inv₀ (pow_pos hr v.length) (pow_pos hr N)).2 hvpow
  calc
    ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ c v / r ^ v.length := hjet
    _ ≤ M / r ^ v.length := div_le_div_of_nonneg_right hC (pow_nonneg hr.le _)
    _ = M * (r ^ v.length)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ M * (r ^ N)⁻¹ := mul_le_mul_of_nonneg_left hinv hM
    _ = M / r ^ N := by rw [div_eq_mul_inv]
    _ ≤ weightedFringe_weightJetConstant X N / r ^ N := by rw [← hEq]

private theorem weightedFringe_weightJets_scaled (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι) (i : ι)
    (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hp : X.LabelWeighted array sign j α)
    {Mctrl : ℝ} {pwctrl : ℕ} {εctrl : VanishingModulus}
    (hctrl : ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos)
      X.boxRoom Mctrl pwctrl εctrl (T.test i))
    (herr : (T.test i).geometry.error.value z.re ≤ 1)
    (hgap : ∀ l : Fin m, j < l →
      0 ≤ (T.test i).path.referenceLog j z.re - (T.test i).path.referenceLog l z.re)
    (N : ℕ) :
    ∃ η C₀ M : ℝ, ∃ g : ComplexSpace (n + k) → ℂ,
      0 < η ∧ η ≤ 1 ∧ 1 ≤ C₀ ∧ 0 ≤ M ∧
      AnalyticOnNhd ℂ g (Metric.ball ((T.test i).input z)
        (η / (C₀ * Real.exp ((T.test i).path.referenceLog j z.re + 1)) ^ (m + 1))) ∧
      (∀ x ∈ Metric.ball ((T.test i).input z)
        (η / (C₀ * Real.exp ((T.test i).path.referenceLog j z.re + 1)) ^ (m + 1)),
        binModulus X.extension X.binNode x = Real.exp (g x).re) ∧
      (∀ x ∈ Metric.ball ((T.test i).input z)
        (η / (C₀ * Real.exp ((T.test i).path.referenceLog j z.re + 1)) ^ (m + 1)),
        ‖g x - g ((T.test i).input z)‖ ≤ 1) ∧
      ∀ p : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) ((T.test i).input z)‖ ≤
          M / (η / (C₀ * Real.exp ((T.test i).path.referenceLog j z.re + 1)) ^ (m + 1)) ^ N := by
  obtain ⟨η, C₀, hη, hη1, hC₀, g, hana, hmod, hosc⟩ :=
    weightedFringe_weightBall_scaled X array R' T i sign j α z hz hp hctrl herr hgap
  let W : ℝ := Real.exp ((T.test i).path.referenceLog j z.re + 1)
  let r : ℝ := η / (C₀ * W) ^ (m + 1)
  have hW : 1 ≤ W := by
    dsimp [W]
    apply Real.one_le_exp_iff.mpr
    have h := (T.test i).geometry.reference_positive sign j j z.re hz.1
    linarith
  have hden : 1 ≤ (C₀ * W) ^ (m + 1) := by
    apply one_le_pow₀
    have hprod := mul_le_mul hC₀ hW (by norm_num) (by positivity)
    simpa using hprod
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one₀ (by positivity)).2 (le_trans hη1 hden)
  obtain ⟨M, hM, hjet⟩ := weightedFringe_weightJets_uniform_allBins X
    N hr hr1 hana hmod hosc
  refine ⟨η, C₀, M, g, hη, hη1, hC₀, hM, ?_, ?_, ?_, ?_⟩
  · simpa [r, W] using hana
  · intro x hx
    exact hmod x (by simpa [r, W] using hx)
  · intro x hx
    exact hosc x (by simpa [r, W] using hx)
  · intro p v hv
    exact hjet p v hv

private theorem weightedFringe_plan_chartControlled (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i)) :
    2 + X.extraWeight ≤ (X.plan array R').working.minimumSideWeight ∧
      ∃ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∀ i,
        ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos) X.boxRoom M pw εm (T.test i) := by
  exact X.plan_chartControlled array R' T E'


private theorem weightedFringe_product_jet_bound (X : MixedWeightedChart word A)
    (p : ℤ) (v : List (ComplexDerivativeSlot (n + k)))
    {U : Set (ComplexSpace (n + k))} {x₀ : ComplexSpace (n + k)}
    (Mw Mf : ℝ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    {f : ComplexSpace (n + k) → ℂ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight p x : ℂ)) U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hwjet : ∀ q : List (ComplexDerivativeSlot (n + k)), q.length ≤ v.length →
      ‖complexIndependentJet q (fun x => (X.weight p x : ℂ)) x₀‖ ≤ Mw)
    (hfjet : ∀ q : List (ComplexDerivativeSlot (n + k)), q.length ≤ v.length →
      ‖complexIndependentJet q f x₀‖ ≤ Mf) :
    ∃ B : ℝ, 0 ≤ B ∧
      ‖complexIndependentJet v (fun x => (X.weight p x : ℂ) * f x) x₀‖ ≤ B * Mw * Mf := by
  obtain ⟨B, hB, hprod⟩ := MixedWeightedChart.jet_mul_bound v
  exact ⟨B, hB, hprod (fun x => (X.weight p x : ℂ)) f x₀ U Mw Mf
    hU hx₀ hw hf hwjet hfjet⟩

private theorem weightedFringe_logPlusNorm_le_of_norm_le_exp {z : ℂ} {G : ℝ}
    (hG : 0 ≤ G) (hz : ‖z‖ ≤ Real.exp G) : logPlusNorm z ≤ G := by
  unfold logPlusNorm
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hG) hz

private theorem weightedFringe_finiteSum_log_bound {κ : Type}
    (s : Finset κ) (f : κ → ComplexSpace (n + k) → ℂ)
    {U : Set (ComplexSpace (n + k))} {x₀ : ComplexSpace (n + k)}
    (v : List (ComplexDerivativeSlot (n + k))) (G : ℝ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hG : 0 ≤ G)
    (hcard : 1 ≤ s.card)
    (hcont : ∀ q ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f q) U)
    (hjet : ∀ q ∈ s, ‖complexIndependentJet v (f q) x₀‖ ≤ Real.exp G) :
    logPlusNorm (complexIndependentJet v (fun x => ∑ q ∈ s, f q x) x₀) ≤
      G + Real.log (s.card : ℝ) := by
  have hsumCont : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ q ∈ s, f q x) U :=
    ContDiffOn.sum (fun q hq => hcont q hq)
  have hjetSum := weightedFringe_complexIndependentJet_finset_sum s f hU hcont v hx₀
  have hsumNorm : ‖∑ q ∈ s, complexIndependentJet v (f q) x₀‖ ≤
      (s.card : ℝ) * Real.exp G := by
    calc
      ‖∑ q ∈ s, complexIndependentJet v (f q) x₀‖ ≤
          ∑ q ∈ s, ‖complexIndependentJet v (f q) x₀‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ s, Real.exp G := by
        apply Finset.sum_le_sum
        intro q hq
        exact hjet q hq
      _ = (s.card : ℝ) * Real.exp G := by simp
  have hcardPos : 0 < (s.card : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hcard
  have hcardOne : 1 ≤ (s.card : ℝ) := by exact_mod_cast hcard
  have hG' : 0 ≤ G + Real.log (s.card : ℝ) :=
    add_nonneg hG (Real.log_nonneg hcardOne)
  have hnormExp : (s.card : ℝ) * Real.exp G =
      Real.exp (G + Real.log (s.card : ℝ)) := by
    rw [Real.exp_add, Real.exp_log hcardPos]
    ring
  rw [hjetSum]
  exact weightedFringe_logPlusNorm_le_of_norm_le_exp hG'
    (hsumNorm.trans_eq hnormExp)

private theorem weightedFringe_eventuallyAnd {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {P Q : ℝ → RateThreshold m → Prop}
    (hP : EventuallyInThreshold T P) (hQ : EventuallyInThreshold T Q) :
    EventuallyInThreshold T (fun K H => P K H ∧ Q K H) := by
  rcases hP with ⟨K₁, H₁, h₁, hp⟩
  rcases hQ with ⟨K₂, H₂, h₂, hq⟩
  refine ⟨max K₁ K₂, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h₁ e he
    · exact h₂ e he
  · intro K H hK hH
    have hKeep₁ : ∀ e ∈ H₁.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append_left _ he)
    have hKeep₂ : ∀ e ∈ H₂.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append_right _ he)
    exact ⟨hp K H (le_trans (le_max_left _ _) hK) hKeep₁,
      hq K H (le_trans (le_max_right _ _) hK) hKeep₂⟩

private theorem weightedFringe_eventuallyForallMem {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {β : Type} (L : List β)
    (P : ∀ t, t ∈ L → ℝ → RateThreshold m → Prop)
    (h : ∀ t ht, EventuallyInThreshold T (P t ht)) :
    EventuallyInThreshold T (fun K H => ∀ t ht, P t ht K H) := by
  induction L with
  | nil =>
      refine ⟨0, ⟨[]⟩, ?_, ?_⟩
      · intro e he
        simp at he
      · intro K H hK hKeep t ht
        simp at ht
  | cons t L ih =>
      have htail : ∀ t' ht', EventuallyInThreshold T
          (P t' (List.mem_cons_of_mem t ht')) := by
        intro t' ht'
        exact h t' (List.mem_cons_of_mem t ht')
      have eTail := ih (fun t' ht' => P t' (List.mem_cons_of_mem t ht')) htail
      have eHead := h t List.mem_cons_self
      have eBoth := weightedFringe_eventuallyAnd eHead eTail
      rcases eBoth with ⟨K₀, H₀, hExpr, hBoth⟩
      refine ⟨K₀, H₀, hExpr, ?_⟩
      intro K H hK hKeep t' ht'
      have hb := hBoth K H hK hKeep
      rcases List.mem_cons.mp ht' with heq | hmem
      · subst t'
        exact hb.1
      · exact hb.2 t' hmem

private theorem weightedFringe_activeBins (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R' : PacketRequest m n k b}
    {T : PacketTest F n b R'}
    {seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T}
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hl : R'.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hp : X.LabelWeighted array sign j α) {z : ℂ}
    (hz : z ∈ E'.domain sign ⟨j.castSucc, α⟩) (hν : 0 ≤ X.charge α) :
    ∃ p : ℤ, T.input z ∈ X.binAnnulus p ∧
      ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
        T.input z ∈
          (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extractDomain j.val := by
  have hweighted := (X.weighted_jet_eq array hE hl hp hz).1 hν |>.1
  change T.input z ∈ ⋃ p : ℤ,
      X.binAnnulus p ∩
        (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) (p - 1)).extractDomain j.val ∩
        (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) p).extractDomain j.val ∩
        (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) (p + 1)).extractDomain j.val at hweighted
  obtain ⟨p, hpdom⟩ := Set.mem_iUnion.mp hweighted
  refine ⟨p, hpdom.1.1.1, ?_⟩
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with hq | hq | hq
  · rw [hq]
    exact hpdom.1.1.2
  · rw [hq]
    exact hpdom.1.2
  · rw [hq]
    exact hpdom.2

private theorem weightedFringe_weightedValue_jet_log_bound
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (p : ℤ)
    (v : List (ComplexDerivativeSlot (n + k)))
    {U : Set (ComplexSpace (n + k))} {x₀ : ComplexSpace (n + k)}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hannulus : ∀ x ∈ U, x ∈ X.binAnnulus p)
    (Mw Me : ℝ)
    (hwcont : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) U)
    (hfcont : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres ν hν stage q).extract j hj α) U)
    (hwjet : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w (fun x => (X.weight q x : ℂ)) x₀‖ ≤ Mw)
    (hfjet : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w ((X.rawPres ν hν stage q).extract j hj α) x₀‖ ≤ Me)
    (hcard : 1 ≤ ({p - 1, p, p + 1} : Finset ℤ).card) :
    ∃ G : ℝ, 0 ≤ G ∧
      logPlusNorm (complexIndependentJet v
        (X.weightedValue ν hν stage j hj α) x₀) ≤
          G + Real.log (({p - 1, p, p + 1} : Finset ℤ).card : ℝ) := by
  let bins : Finset ℤ := {p - 1, p, p + 1}
  let f : ℤ → ComplexSpace (n + k) → ℂ := fun q x =>
    (X.weight q x : ℂ) * (X.rawPres ν hν stage q).extract j hj α x
  have hfun : X.weightedValue ν hν stage j hj α =ᶠ[𝓝 x₀]
      (fun x => ∑ q ∈ bins, f q x) := by
    filter_upwards [hU.mem_nhds hx₀] with x hx
    exact X.weightedValue_eq_sum ν hν stage j hj α p (hannulus x hx)
  have hjetEq :=
    (weightedFringe_complexIndependentJet_eventuallyEq hfun v).self_of_nhds
  obtain ⟨B, hB, hprod⟩ := MixedWeightedChart.jet_mul_bound v
  let G : ℝ := Real.log (max 1 (B * Mw * Me))
  have hG : 0 ≤ G := Real.log_nonneg (le_max_left _ _)
  have hproduct : ∀ q ∈ bins,
      ‖complexIndependentJet v (f q) x₀‖ ≤ Real.exp G := by
    intro q hq
    have hbound := hprod (fun x => (X.weight q x : ℂ))
      ((X.rawPres ν hν stage q).extract j hj α) x₀ U Mw Me hU hx₀
      (hwcont q hq) (hfcont q hq) (hwjet q hq) (hfjet q hq)
    have hle : B * Mw * Me ≤ max 1 (B * Mw * Me) := le_max_right _ _
    calc
      ‖complexIndependentJet v (f q) x₀‖ ≤ B * Mw * Me := by simpa [f] using hbound
      _ ≤ max 1 (B * Mw * Me) := hle
      _ = Real.exp G := (Real.exp_log (lt_of_lt_of_le zero_lt_one
        (le_max_left _ _))).symm
  have hsum := weightedFringe_finiteSum_log_bound bins f v G hU hx₀ hG hcard
    (fun q hq => (hwcont q hq).mul (hfcont q hq)) hproduct
  refine ⟨G, hG, ?_⟩
  rw [hjetEq]
  simpa [bins, f] using hsum

private theorem weightedFringe_weightedValue_exp_bound
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (p : ℤ)
    (v : List (ComplexDerivativeSlot (n + k)))
    {U : Set (ComplexSpace (n + k))} {x₀ : ComplexSpace (n + k)}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hannulus : ∀ x ∈ U, x ∈ X.binAnnulus p)
    (Mw Me rw re c s : ℝ) (N : ℕ) (hvN : v.length ≤ N)
    (hMw : 0 ≤ Mw) (hMe : 0 ≤ Me) (hrw : 0 < rw) (hre : 0 < re)
    (hwcont : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) U)
    (hfcont : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres ν hν stage q).extract j hj α) U)
    (hwjet : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w (fun x => (X.weight q x : ℂ)) x₀‖ ≤ Mw / rw ^ N)
    (hfjet : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w ((X.rawPres ν hν stage q).extract j hj α) x₀‖ ≤
          Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N)
    (hcard : 1 ≤ ({p - 1, p, p + 1} : Finset ℤ).card) :
    ∃ B Gfac : ℝ, 0 ≤ B ∧ 0 ≤ Real.log (max 1 Gfac) ∧
      Gfac = (max 1 B) *
        ((max 1 Mw * Real.exp ((N : ℝ) * (-Real.log rw))) *
          (max 1 Me * (Real.exp (c * s) *
            Real.exp ((N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re))))) ∧
      logPlusNorm (complexIndependentJet v
        (X.weightedValue ν hν stage j hj α) x₀) ≤
          Real.log (max 1 Gfac) +
            Real.log (({p - 1, p, p + 1} : Finset ℤ).card : ℝ) := by
  let bins : Finset ℤ := {p - 1, p, p + 1}
  let f : ℤ → ComplexSpace (n + k) → ℂ := fun q x =>
    (X.weight q x : ℂ) * (X.rawPres ν hν stage q).extract j hj α x
  obtain ⟨B, hB, hmul⟩ := MixedWeightedChart.jet_mul_bound v
  let B₁ := max 1 B
  let Mw₁ := max 1 Mw
  let Me₁ := max 1 Me
  let Aw := (N : ℝ) * (-Real.log rw)
  let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
  let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
    (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
  have hfactor := weightedFringe_productFactors_exp B Mw Me rw re c s N hB hMw hMe hrw hre
  have hfac : B * (Mw / rw ^ N) *
      (Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N) ≤
        Real.exp (Real.log (max 1 Gfac)) := by
    simpa [Gfac, B₁, Mw₁, Me₁, Aw, Ae] using hfactor.2
  have hfun : X.weightedValue ν hν stage j hj α =ᶠ[𝓝 x₀]
      (fun x => ∑ q ∈ bins, f q x) := by
    filter_upwards [hU.mem_nhds hx₀] with x hx
    exact X.weightedValue_eq_sum ν hν stage j hj α p (hannulus x hx)
  have hjetEq := (weightedFringe_complexIndependentJet_eventuallyEq hfun v).self_of_nhds
  have hproduct : ∀ q ∈ bins,
      ‖complexIndependentJet v (f q) x₀‖ ≤ Real.exp (Real.log (max 1 Gfac)) := by
    intro q hq
    have hbound := hmul (fun x => (X.weight q x : ℂ))
      ((X.rawPres ν hν stage q).extract j hj α) x₀ U
      (Mw / rw ^ N) (Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N)
      hU hx₀ (hwcont q hq) (hfcont q hq)
      (fun w hw => hwjet q hq w hw)
      (fun w hw => hfjet q hq w hw)
    calc
      ‖complexIndependentJet v (f q) x₀‖ ≤
          B * (Mw / rw ^ N) *
            (Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N) := by
        simpa [f] using hbound
      _ ≤ Real.exp (Real.log (max 1 Gfac)) := hfac
  have hsum := weightedFringe_finiteSum_log_bound bins f v
    (Real.log (max 1 Gfac)) hU hx₀ hfactor.1 hcard
    (fun q hq => (hwcont q hq).mul (hfcont q hq)) hproduct
  refine ⟨B, Gfac, hB, hfactor.1, ?_, ?_⟩
  · rfl
  · rw [hjetEq]
    simpa [bins, f] using hsum

private theorem weightedFringe_weightedValue_exp_bound_fixedB
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (p : ℤ)
    (v : List (ComplexDerivativeSlot (n + k)))
    {U : Set (ComplexSpace (n + k))} {x₀ : ComplexSpace (n + k)}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hannulus : ∀ x ∈ U, x ∈ X.binAnnulus p)
    (B Mw Me rw re c s : ℝ) (N : ℕ) (hvN : v.length ≤ N)
    (hB : 0 ≤ B) (hMw : 0 ≤ Mw) (hMe : 0 ≤ Me) (hrw : 0 < rw) (hre : 0 < re)
    (hmul : ∀ (f g : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
      (V : Set (ComplexSpace (n + k))) (Mf Mg : ℝ), IsOpen V → x ∈ V →
      ContDiffOn ℝ (⊤ : ℕ∞) f V → ContDiffOn ℝ (⊤ : ℕ∞) g V →
      (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w f x‖ ≤ Mf) →
      (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w g x‖ ≤ Mg) →
      ‖complexIndependentJet v (fun y => f y * g y) x‖ ≤ B * Mf * Mg)
    (hwcont : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) U)
    (hfcont : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ContDiffOn ℝ (⊤ : ℕ∞) ((X.rawPres ν hν stage q).extract j hj α) U)
    (hwjet : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w (fun x => (X.weight q x : ℂ)) x₀‖ ≤ Mw / rw ^ N)
    (hfjet : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w ((X.rawPres ν hν stage q).extract j hj α) x₀‖ ≤
          Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N)
    (hcard : 1 ≤ ({p - 1, p, p + 1} : Finset ℤ).card) :
    ∃ Gfac : ℝ, 0 ≤ Real.log (max 1 Gfac) ∧
      Gfac = (max 1 B) *
        ((max 1 Mw * Real.exp ((N : ℝ) * (-Real.log rw))) *
          (max 1 Me * (Real.exp (c * s) *
            Real.exp ((N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re))))) ∧
      logPlusNorm (complexIndependentJet v
        (X.weightedValue ν hν stage j hj α) x₀) ≤
          Real.log (max 1 Gfac) +
            Real.log (({p - 1, p, p + 1} : Finset ℤ).card : ℝ) := by
  let bins : Finset ℤ := {p - 1, p, p + 1}
  let f : ℤ → ComplexSpace (n + k) → ℂ := fun q y =>
    (X.weight q y : ℂ) * (X.rawPres ν hν stage q).extract j hj α y
  let B₁ := max 1 B
  let Mw₁ := max 1 Mw
  let Me₁ := max 1 Me
  let Aw := (N : ℝ) * (-Real.log rw)
  let Ae := (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log re)
  let Gfac := B₁ * ((Mw₁ * Real.exp Aw) *
    (Me₁ * (Real.exp (c * s) * Real.exp Ae)))
  let G := Real.log (max 1 Gfac)
  have hfactor := weightedFringe_productFactors_exp B Mw Me rw re c s N hB hMw hMe hrw hre
  have hG : 0 ≤ G := by dsimp [G]; exact hfactor.1
  have hfac : B * (Mw / rw ^ N) *
      (Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N) ≤ Real.exp G := by
    simpa [G, Gfac, B₁, Mw₁, Me₁, Aw, Ae] using hfactor.2
  have hfun : X.weightedValue ν hν stage j hj α =ᶠ[𝓝 x₀]
      (fun y => ∑ q ∈ bins, f q y) := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    exact X.weightedValue_eq_sum ν hν stage j hj α p (hannulus y hy)
  have hjetEq := (weightedFringe_complexIndependentJet_eventuallyEq hfun v).self_of_nhds
  have hproduct : ∀ q ∈ bins, ‖complexIndependentJet v (f q) x₀‖ ≤ Real.exp G := by
    intro q hq
    have hmulBound := hmul (fun y => (X.weight q y : ℂ))
      ((X.rawPres ν hν stage q).extract j hj α) x₀ U (Mw / rw ^ N)
      (Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N)
      hU hx₀ (hwcont q hq) (hfcont q hq)
      (fun w hw => hwjet q hq w hw) (fun w hw => hfjet q hq w hw)
    calc
      ‖complexIndependentJet v (f q) x₀‖ ≤
          B * (Mw / rw ^ N) * (Me * Real.exp (c * s) * (((N : ℝ) + 1) / re) ^ N) := by
        simpa [f] using hmulBound
      _ ≤ Real.exp G := hfac
  have hsum := weightedFringe_finiteSum_log_bound bins f v G hU hx₀ hG hcard
    (fun q hq => (hwcont q hq).mul (hfcont q hq)) hproduct
  refine ⟨Gfac, hG, rfl, ?_⟩
  rw [hjetEq]
  simpa [bins, f] using hsum

private theorem weightedFringe_weightedValue_commonBall
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (p : ℤ)
    (v : List (ComplexDerivativeSlot (n + k))) (N : ℕ) (hvn : v.length ≤ N)
    {x₀ : ComplexSpace (n + k)} {r rw : ℝ} {g : ComplexSpace (n + k) → ℂ}
    (hr : 0 < r) (hrw : 0 < rw) (hrrw : r ≤ rw)
    (hana : AnalyticOnNhd ℂ g (Metric.ball x₀ rw))
    (hmod : ∀ x ∈ Metric.ball x₀ rw,
      binModulus X.extension X.binNode x = Real.exp (g x).re)
    (Mw Me c s : ℝ) (hMw : 0 ≤ Mw) (hMe : 0 ≤ Me)
    (hre : 0 < r)
    (hannulus : ∀ x ∈ Metric.ball x₀ r, x ∈ X.binAnnulus p)
    (hfcont : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres ν hν stage q).extract j hj α) (Metric.ball x₀ r))
    (hwjet : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w (fun x => (X.weight q x : ℂ)) x₀‖ ≤ Mw / rw ^ N)
    (hfjet : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w ((X.rawPres ν hν stage q).extract j hj α) x₀‖ ≤
          Me * Real.exp (c * s) * (((N : ℝ) + 1) / r) ^ N)
    (hcard : 1 ≤ ({p - 1, p, p + 1} : Finset ℤ).card) :
    ∃ B Gfac : ℝ, 0 ≤ B ∧ 0 ≤ Real.log (max 1 Gfac) ∧
      Gfac = (max 1 B) *
        ((max 1 Mw * Real.exp ((N : ℝ) * (-Real.log rw))) *
          (max 1 Me * (Real.exp (c * s) *
            Real.exp ((N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log r))))) ∧
      logPlusNorm (complexIndependentJet v
        (X.weightedValue ν hν stage j hj α) x₀) ≤
          Real.log (max 1 Gfac) +
            Real.log (({p - 1, p, p + 1} : Finset ℤ).card : ℝ) := by
  have hU : IsOpen (Metric.ball x₀ r) := Metric.isOpen_ball
  have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hgcont : ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball x₀ rw) :=
    (hana.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have hwcont : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) (Metric.ball x₀ r) := by
    intro q hq
    have hwcont₀ := weightedFringe_weight_contDiffOn X q hgcont hmod
    exact hwcont₀.mono (Metric.ball_subset_ball hrrw)
  have hwjet' : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ v.length →
        ‖complexIndependentJet w (fun x => (X.weight q x : ℂ)) x₀‖ ≤ Mw / rw ^ N :=
    hwjet
  exact weightedFringe_weightedValue_exp_bound X ν hν stage j hj α p v hU hx₀
    hannulus Mw Me rw r c s N hvn hMw hMe hrw hr
    hwcont hfcont hwjet' hfjet hcard

set_option maxHeartbeats 0 in
private theorem weightedFringe_pole_label_word_growth
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hl : (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hp : X.LabelWeighted array sign j α) (hν : 0 ≤ X.charge α)
    (hjpole : j ≤ X.binNode)
    (v : List (ComplexDerivativeSlot (n + k)))
    (hv : v ∈ (X.plan array R').working.derivatives) :
    EventuallyInThreshold T (fun K H => ∀ i z,
      z ∈ ((T.test i).geometry.room sign j).fringe →
      z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ →
      H.Ready (T.test i).path z.re →
      logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet v z) ≤
        K * (((T.test i).geometry.determination sign j).scale j z).re) := by
  let N : ℕ := v.length
  let d : ℕ := m + 1
  obtain ⟨Cex, ε₀, Me, c, Np, hCex, hε₀, hMe, hc, hprefix⟩ :=
    X.prefix_pole_ball j α hp.2.2.1 hjpole hν
  let ε : ℝ := min 1 ε₀
  have hε : 0 < ε := lt_min one_pos hε₀
  have hε1 : ε ≤ 1 := min_le_left _ _
  let η : ℝ := weightedFringe_weightEta X
  let Cw : ℝ := weightedFringe_weightRadiusConstant X
  let Mw : ℝ := weightedFringe_weightJetConstant X v.length
  have hcoeff : 0 ≤ ∑ l : Fin m, |F.coefficient X.binNode l| :=
    Finset.sum_nonneg fun l _ => abs_nonneg _
  have hLbg : 0 ≤ Classical.choose (weightedFringe_background_lipschitz X X.binNode) :=
    (Classical.choose_spec (weightedFringe_background_lipschitz X X.binNode)).1
  have hη : 0 < η := by
    dsimp [η, weightedFringe_weightEta]
    positivity
  have hη1 : η ≤ 1 := by
    dsimp [η, weightedFringe_weightEta]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hcoeff, hLbg]
  have hCw : 1 ≤ Cw := by
    dsimp [Cw, weightedFringe_weightRadiusConstant]
    exact le_trans (Classical.choose_spec X.point_motion).1 (le_max_left _ _)
  obtain ⟨B, hB, hMul⟩ := MixedWeightedChart.jet_mul_bound v
  obtain ⟨Hgeo, hGeoExpr, hGeoReady⟩ :=
    weightedFringe_geometry_ready T X.nodes_pos
  rcases weightedFringe_plan_chartControlled X array R' T E' with
    ⟨hside, Mctrl, pw, εm, hctrlFixed⟩
  obtain ⟨Hband, hBandChart, hBandAll⟩ :=
    X.pole_band (X.charge α) hν j hp.2.2.1 hjpole
      (X.plan array R').working hside Mctrl pw εm
  obtain ⟨Ka, Hangle, hKa, hAngleChart, hAngleAll⟩ :=
    X.pole_angular (X.charge α) hν j hp.2.2.1 hjpole
      (X.plan array R').working hside Mctrl pw εm
  let A₀ : ℝ := Real.log (max 1 B) + Real.log (max 1 Mw) +
    (N : ℝ) * (-Real.log η) +
    (N : ℝ) * (d : ℝ) * (Real.log Cw + 1) +
    Real.log (max 1 Me) + (N : ℝ) * Real.log ((N : ℝ) + 1) +
    (N : ℝ) * (-Real.log ε) + (N : ℝ) * ((d + Np : ℕ) : ℝ) * (Real.log Cex + 1) + Np
  let cL : ℝ := (N : ℝ) * (d : ℝ) +
    (N : ℝ) * ((d + Np : ℕ) : ℝ) + Np
  let cs : ℝ := ((N : ℝ) + 1) * c + (Np : ℝ) * ((N : ℝ) + 1) * Ka
  have hcs : 0 ≤ cs := by dsimp [cs]; positivity
  obtain ⟨T₀, K₀, hT₀, hK₀, hAbsorb⟩ :=
    weightedFringe_affine_absorb A₀ cL cs T.commonBound T.commonBound_positive hcs
  let Hbase : RateThreshold m :=
    ⟨(Hgeo.comparisons ++ Hband.comparisons) ++ Hangle.comparisons⟩
  let H₀ : RateThreshold m := ⟨Hbase.comparisons ++ [(.logarithm j, T₀)]⟩
  have hExpr : ∀ e ∈ H₀.comparisons,
      ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    simp only [H₀, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · simp only [Hbase, List.mem_append] at he
      rcases he with he | he
      · rcases he with he | he
        · exact hGeoExpr e he
        · exact weightedFringe_chartComparison_mem T (hBandChart e he)
      · exact weightedFringe_chartComparison_mem T (hAngleChart e he)
    · rcases he with rfl
      obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
      exact ⟨t, ht, hte.symm⟩
  have hGeoIntoBase : ∀ e ∈ Hgeo.comparisons, e ∈ Hbase.comparisons := by
    intro e he
    simp only [Hbase, List.mem_append]
    exact Or.inl (Or.inl he)
  have hBandIntoBase : ∀ e ∈ Hband.comparisons, e ∈ Hbase.comparisons := by
    intro e he
    simp only [Hbase, List.mem_append]
    exact Or.inl (Or.inr he)
  have hAngleIntoBase : ∀ e ∈ Hangle.comparisons, e ∈ Hbase.comparisons := by
    intro e he
    simp only [Hbase, List.mem_append]
    exact Or.inr he
  refine ⟨K₀, H₀, hExpr, ?_⟩
  intro K H hK hKeep i z hfringe admitted hready
  let Ti := T.test i
  let x₀ := Ti.input z
  have hReadyGeo : Hgeo.Ready Ti.path z.re := fun e he =>
    hready e (hKeep e (List.mem_append_left _ (hGeoIntoBase e he)))
  have hgeom := hGeoReady i sign j z hfringe.1 hReadyGeo
  have herr : Ti.geometry.error.value z.re ≤ 1 := hgeom.1
  have hgap : ∀ l : Fin m, j < l →
      0 ≤ Ti.path.referenceLog j z.re - Ti.path.referenceLog l z.re := hgeom.2
  have hReadyLog := hready (.logarithm j, T₀)
    (hKeep _ (List.mem_append_right _ (by simp [H₀])))
  change T₀ ≤ Ti.path.referenceLog j z.re at hReadyLog
  have hweightedJet := (X.weighted_jet_eq array (hE i) hl hp admitted).1 hν
  have hStage : bandStage X.binNode j.val = false := by
    simp [bandStage]
    omega
  have hweightedDomain : Ti.input z ∈ X.weightedDomain (X.charge α) hν false j.val := by
    simpa [hStage, Ti, PacketTest.input] using hweightedJet.1
  obtain ⟨p₀, hp₀⟩ := Set.mem_iUnion.mp hweightedDomain
  have hright : ChartTestRooms (X.baseExtension.restrict X.radius X.radius_pos) Ti := hrooms i
  have hReadyBand : Hband.Ready Ti.path z.re := fun e he =>
    hready e (hKeep e (List.mem_append_left _ (hBandIntoBase e he)))
  have hregSector := hBandAll Ti (hctrlFixed i) sign z hfringe.1 hReadyBand hright
  have hReadyAngle : Hangle.Ready Ti.path z.re := fun e he =>
    hready e (hKeep e (List.mem_append_left _ (hAngleIntoBase e he)))
  obtain ⟨δ, hδ, hδ1, hsep, hmarginBand, hmarginFringe⟩ :=
    hAngleAll Ti (hctrlFixed i) sign z hfringe.1 hReadyAngle hright
  obtain ⟨W, s, hW, hs, hWexp, hsEq, hscales, hreal, hbuffer⟩ :=
    weightedFringe_fringe_scale_bounds X array R' T E' i sign j z
      hfringe.1 hfringe hside (hctrlFixed i) herr hgap
  have hmargin : Real.log δ⁻¹ ≤ Ka * s := by
    have h := hmarginFringe hfringe
    simpa [hsEq] using h
  let rw : ℝ := η / (Cw * W) ^ d
  have hrw : 0 < rw := by dsimp [rw]; positivity
  have hrw1 : rw ≤ 1 := by
    dsimp [rw]
    have hden : 1 ≤ (Cw * W) ^ d :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCw hW)
    exact (div_le_one₀ (by positivity)).2 (le_trans hη1 hden)
  obtain ⟨g, hg, hmod, hosc⟩ :=
    weightedFringe_weightBall_uniform X array R' T i sign j α z hfringe.1 hp
      (hctrlFixed i) W hW hscales
  have hMweight := weightedFringe_weightJets_uniform_fixed X N hrw hrw1 hg hmod hosc
  have hMw : 0 ≤ Mw := by simpa [Mw, N] using hMweight.1
  have hWjet : ∀ q : ℤ, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
      ‖complexIndependentJet w (fun x => (X.weight q x : ℂ)) x₀‖ ≤ Mw / rw ^ N := by
    intro q w hw
    simpa [Mw, N] using hMweight.2 q w (by simpa [N] using hw)
  obtain ⟨p, hAnnulus, hActive⟩ :=
    weightedFringe_activeBins X array (hE i) hl hp admitted hν
  obtain ⟨rA, hrA, hAnnulusBall⟩ := weightedFringe_annulus_ball X p hAnnulus
  let bins : Finset ℤ := {p - 1, p, p + 1}
  have hActive' : ∀ q ∈ bins,
      x₀ ∈ (X.rawPres (X.charge α) hν false q).extractDomain j.val := by
    intro q hq
    simpa [bins, hStage, x₀, Ti, PacketTest.input] using hActive q hq
  have hOpenBin : binModulus X.extension X.binNode x₀ ∈ binOpen p := by
    have hx := hAnnulus
    change complexOrdinaryPart x₀ ∈ X.extension.domain ∧
      binModulus X.extension X.binNode x₀ ∈ binOpen p at hx
    exact hx.2
  have hbin : ∀ q ∈ bins, binModulus X.extension X.binNode x₀ ∈ binRange q := by
    intro q hq
    have hqbound : p - 1 ≤ q ∧ q ≤ p + 1 := by
      simp only [bins, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq | hq | hq <;> subst q <;> omega
    exact binOpen_subset_binRange hqbound hOpenBin
  let rE : ℝ := ε * δ ^ Np * Real.exp (-(c * s)) / (Cex * W) ^ (d + Np)
  have hrE : 0 < rE := by dsimp [rE]; positivity
  have hrE1 : rE ≤ 1 := by
    dsimp [rE]
    have hcs0 : 0 ≤ c * s := mul_nonneg hc hs
    have hExp : Real.exp (-(c * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr hcs0
    have hδpow : δ ^ Np ≤ 1 := pow_le_one₀ (by positivity) hδ1
    have hbase : 1 ≤ Cex * W := one_le_mul_of_one_le_of_one_le hCex hW
    have hden : 1 ≤ (Cex * W) ^ (d + Np) := one_le_pow₀ hbase
    apply (div_le_one₀ (by positivity)).2
    calc
      ε * δ ^ Np * Real.exp (-(c * s)) ≤ ε * 1 * Real.exp (-(c * s)) := by
        gcongr
      _ ≤ ε * 1 * 1 := by gcongr
      _ ≤ 1 := by nlinarith [hε1]
      _ ≤ (Cex * W) ^ (d + Np) := hden
  have hR₀ : 0 < poleCauchyRadius m Np Cex ε₀ c W s δ := by
    dsimp [poleCauchyRadius]
    positivity
  have hrER₀ : rE ≤ poleCauchyRadius m Np Cex ε₀ c W s δ := by
    dsimp [rE, ε, d, poleCauchyRadius]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hδ.le _))
        (Real.exp_nonneg _))
      (pow_nonneg (mul_nonneg (le_trans zero_le_one hCex)
        (le_trans zero_le_one hW)) _)
  have hExtract : ∀ q ∈ bins,
      AnalyticOnNhd ℂ ((X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α)
        (Metric.ball x₀ rE) ∧
      (∀ y ∈ Metric.ball x₀ rE,
        ‖(X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α y‖ ≤
          Me * W ^ Np * δ⁻¹ ^ Np * Real.exp (c * s)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α)
        (Metric.ball x₀ rE) ∧
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w
          ((X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α) x₀‖ ≤
            Me * W ^ Np * δ⁻¹ ^ Np * Real.exp (c * s) * (((N : ℝ) + 1) / rE) ^ N := by
    intro q hq
    let P := X.pres (X.charge α) hν false q
    have hprefixData := hprefix q W s δ hW hs hδ hδ1 x₀ (hActive' q hq)
      (hbin q hq) hscales hreal hregSector.1 hregSector.2 hsep
    have hana₀ : AnalyticOnNhd ℂ (P.extract j.val j.isLt.le α)
        (Metric.ball x₀ (poleCauchyRadius m Np Cex ε₀ c W s δ)) := by
      simpa [P, MixedWeightedChart.pres, MixedWeightedChart.charge] using hprefixData.1
    have hbnd₀ : ∀ y ∈ Metric.ball x₀
        (poleCauchyRadius m Np Cex ε₀ c W s δ),
        ‖P.extract j.val j.isLt.le α y‖ ≤
          Me * W ^ Np * δ⁻¹ ^ Np * Real.exp (c * s) := by
      simpa [P, MixedWeightedChart.pres, MixedWeightedChart.charge, inv_pow] using hprefixData.2
    have hboundNonneg : 0 ≤ Me * W ^ Np * δ⁻¹ ^ Np * Real.exp (c * s) := by
      positivity
    have hBundle := weightedFringe_cauchy_ball_bundle hR₀ hrE hrER₀ hrE1
      hana₀ hbnd₀ hboundNonneg N
    have hfun : (X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α =
        P.extract j.val j.isLt.le α := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hfun] using hBundle.1
    · intro y hy
      simpa only [hfun] using hbnd₀ y (Metric.ball_subset_ball hrER₀ hy)
    · simpa only [hfun] using hBundle.2.1
    · intro w hw
      simpa only [hfun] using hBundle.2.2 w hw
  have hcs : 0 ≤ c * s := mul_nonneg hc hs
  let Me' : ℝ := Me * W ^ Np * δ⁻¹ ^ Np
  have hMe' : 0 ≤ Me' := by dsimp [Me']; positivity
  let rCommon : ℝ := min rA (min rw rE)
  have hrCommon : 0 < rCommon := by dsimp [rCommon]; positivity
  have hCommonA : rCommon ≤ rA := by dsimp [rCommon]; exact min_le_left _ _
  have hCommonW : rCommon ≤ rw := by
    dsimp [rCommon]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hCommonE : rCommon ≤ rE := by
    dsimp [rCommon]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hrCommon1 : rCommon ≤ 1 := le_trans hCommonW hrw1
  let U : Set (ComplexSpace (n + k)) := Metric.ball x₀ rCommon
  have hU : IsOpen U := Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := Metric.mem_ball_self hrCommon
  have hAnnulusU : ∀ x ∈ U, x ∈ X.binAnnulus p := by
    intro x hx
    exact hAnnulusBall x (Metric.ball_subset_ball hCommonA hx)
  have hFcont : ∀ q ∈ bins,
      ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α) U := by
    intro q hq
    exact ((hExtract q hq).2.2.1).mono (Metric.ball_subset_ball hCommonE)
  have hgcont : ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball x₀ rw) :=
    (hg.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have hWcont : ∀ q ∈ bins,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) U := by
    intro q hq
    exact (weightedFringe_weight_contDiffOn X q hgcont hmod).mono
      (Metric.ball_subset_ball hCommonW)
  have hWjet' : ∀ q ∈ bins, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ v.length →
        ‖complexIndependentJet w (fun x => (X.weight q x : ℂ)) x₀‖ ≤ Mw / rw ^ N := by
    intro q hq w hw
    exact hWjet q w (by simpa [N] using hw)
  have hFjet' : ∀ q ∈ bins, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ v.length →
        ‖complexIndependentJet w
          ((X.rawPres (X.charge α) hν false q).extract j.val j.isLt.le α) x₀‖ ≤
            Me' * Real.exp (c * s) * (((N : ℝ) + 1) / rE) ^ N := by
    intro q hq w hw
    simpa [Me', N] using (hExtract q hq).2.2.2 w (by simpa [N] using hw)
  have hcard : 1 ≤ bins.card := by
    have hne : bins.Nonempty := ⟨p, by simp [bins]⟩
    exact Nat.succ_le_iff.mpr (Finset.card_pos.mpr hne)
  obtain ⟨Gfac, hGpos, hGfac, hvalueLog⟩ :=
    weightedFringe_weightedValue_exp_bound_fixedB X (X.charge α) hν false
      j.val j.isLt.le α p v hU hx₀U hAnnulusU B Mw Me' rw rE c s N (by rfl)
      hB hMw hMe' hrw hrE hMul hWcont hFcont hWjet' hFjet' hcard
  have hWform : W = Real.exp ((Ti.path.referenceLog j z.re) + 1) := hWexp
  have hAffine := weightedFringe_pole_product_log_affine B Mw Me η ε δ Cw Cex W c s
    (Ti.path.referenceLog j z.re) Ka d N Np hMe hη hε hδ hδ1 hKa hCw hCex hW
    hWform hrw hrw1 hrE hrE1
    hcs hmargin
  have hGbound : Real.log (max 1 Gfac) ≤ A₀ + cL * Ti.path.referenceLog j z.re + cs * s := by
    rw [hGfac]
    convert hAffine using 1 <;>
      dsimp [A₀, cL, cs, d, N, Np, ε] <;> ring_nf <;> ring
  have hAbs := hAbsorb (Ti.path.referenceLog j z.re) s Ti.geometry.sidePower
    hReadyLog Ti.geometry.sidePower_upper hs hbuffer
  have hvalueLog' : logPlusNorm (complexIndependentJet v
      (X.weightedValue (X.charge α) hν false j.val j.isLt.le α) x₀) ≤
      Real.log (max 1 Gfac) + Real.log 3 := by
    have hcard3 : bins.card = 3 := by
      have h₁ : p - 1 ∉ ({p, p + 1} : Finset ℤ) := by simp; omega
      have h₂ : p ∉ ({p + 1} : Finset ℤ) := by simp
      rw [show bins = insert (p - 1) (insert p ({p + 1} : Finset ℤ)) by rfl]
      rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂]
      simp
    simpa [bins, hcard3, x₀, Ti] using hvalueLog
  have hfinish := weightedFringe_finish_envelope hGbound hAbs hvalueLog'
  have hjet := (X.weighted_jet_eq array (hE i) hl hp admitted).1 hν |>.2 v
  change logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet v z) ≤
    K * (((T.test i).geometry.determination sign j).scale j z).re
  have hfinishK : logPlusNorm (complexIndependentJet v
      (X.weightedValue (X.charge α) hν false j.val j.isLt.le α) x₀) ≤ K * s :=
    hfinish.trans (mul_le_mul_of_nonneg_right hK hs)
  rw [hjet]
  simpa [hStage, hsEq, x₀, Ti] using hfinishK

set_option maxHeartbeats 0 in
private theorem weightedFringe_regular_label_word_growth
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hl : (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hp : X.LabelWeighted array sign j α) (hν : 0 ≤ X.charge α)
    (hjreg : X.binNode.val < j.val)
    (v : List (ComplexDerivativeSlot (n + k)))
    (hv : v ∈ (X.plan array R').working.derivatives) :
    EventuallyInThreshold T (fun K H => ∀ i z,
      z ∈ ((T.test i).geometry.room sign j).fringe →
      z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ →
      H.Ready (T.test i).path z.re →
      logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet v z) ≤
        K * (((T.test i).geometry.determination sign j).scale j z).re) := by
  let N : ℕ := v.length
  let d : ℕ := m + 1
  let η : ℝ := weightedFringe_weightEta X
  let Cw : ℝ := weightedFringe_weightRadiusConstant X
  let Mw : ℝ := weightedFringe_weightJetConstant X N
  let coeffNorm : ℝ := ∑ l : Fin m, |F.coefficient X.binNode l|
  let Lbg : ℝ := Classical.choose (weightedFringe_background_lipschitz X X.binNode)
  have hcoeff : 0 ≤ coeffNorm := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hLbg : 0 ≤ Lbg := (Classical.choose_spec
    (weightedFringe_background_lipschitz X X.binNode)).1
  obtain ⟨B, hB, hMul⟩ := MixedWeightedChart.jet_mul_bound v
  obtain ⟨Cex, ε₀, Me, c, hCex, hε₀, hMe, hc, hprefix⟩ :=
    X.prefix_ball j α hjreg hp.2.2.2 hν
  let ε : ℝ := min 1 ε₀
  have hε : 0 < ε := lt_min one_pos hε₀
  have hε1 : ε ≤ 1 := min_le_left _ _
  let A₀ : ℝ := Real.log (max 1 B) + Real.log (max 1 Mw) +
    (N : ℝ) * (-Real.log η) + (N : ℝ) * (d : ℝ) * (Real.log Cw + 1) +
    Real.log (max 1 Me) + (N : ℝ) * Real.log ((N : ℝ) + 1) +
    (N : ℝ) * (-Real.log ε) + (N : ℝ) * (d : ℝ) * (Real.log Cex + 1)
  let cL : ℝ := 2 * (N : ℝ) * (d : ℝ)
  let cs : ℝ := ((N : ℝ) + 1) * c
  have hcs : 0 ≤ cs := by dsimp [cs]; positivity
  obtain ⟨T₀, K₀, hT₀, hK₀, hAbsorb⟩ :=
    weightedFringe_affine_absorb A₀ cL cs T.commonBound T.commonBound_positive hcs
  obtain ⟨Hgeo, hGeoExpr, hGeoReady⟩ :=
    weightedFringe_geometry_ready T X.nodes_pos
  let H₀ : RateThreshold m :=
    ⟨Hgeo.comparisons ++ [(.logarithm j, T₀)]⟩
  have hη : 0 < η := by
    dsimp [η, weightedFringe_weightEta]
    have : 0 < 4 * (coeffNorm + Lbg + 1) := by positivity
    exact one_div_pos.mpr this
  have hη1 : η ≤ 1 := by
    dsimp [η, weightedFringe_weightEta]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hcoeff, hLbg]
  have hCw : 1 ≤ Cw := by
    dsimp [Cw, weightedFringe_weightRadiusConstant]
    exact le_trans (Classical.choose_spec X.point_motion).1 (le_max_left _ _)
  have hExpr : ∀ e ∈ H₀.comparisons,
      ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    simp only [H₀, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact hGeoExpr e he
    · rcases he with rfl
      obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
      exact ⟨t, ht, hte.symm⟩
  refine ⟨K₀, H₀, hExpr, ?_⟩
  intro K H hK hKeep i z hfringe admitted hready
  let Ti := T.test i
  let x₀ := Ti.input z
  have hReadyGeo : Hgeo.Ready Ti.path z.re := fun e he =>
    hready e (hKeep e (List.mem_append_left _ he))
  have hgeom := hGeoReady i sign j z hfringe.1 hReadyGeo
  have herr : Ti.geometry.error.value z.re ≤ 1 := hgeom.1
  have hgap : ∀ l : Fin m, j < l →
      0 ≤ Ti.path.referenceLog j z.re - Ti.path.referenceLog l z.re := hgeom.2
  have hReadyLog := hready (.logarithm j, T₀)
    (hKeep _ (List.mem_append_right _ (by simp [H₀])))
  change T₀ ≤ Ti.path.referenceLog j z.re at hReadyLog
  have hsideChart := weightedFringe_plan_chartControlled X array R' T E'
  rcases hsideChart with ⟨hside, Mctrl, pw, εm, hctrlFixed⟩
  obtain ⟨W, s, hW, hs, hWexp, hsEq, hscales, hreal, hbuffer⟩ :=
    weightedFringe_fringe_scale_bounds X array R' T E' i sign j z
      hfringe.1 hfringe hside (hctrlFixed i) herr hgap
  have hweightBall := weightedFringe_weightBall_uniform X array R' T i sign j α z
    (hfringe.1) hp (hctrlFixed i) W hW hscales
  obtain ⟨g, hg, hmod, hosc⟩ := hweightBall
  let rw : ℝ := η / (Cw * W) ^ d
  have hrw : 0 < rw := by dsimp [rw]; positivity
  have hrw1 : rw ≤ 1 := by
    dsimp [rw]
    have hden : 1 ≤ (Cw * W) ^ d :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCw hW)
    exact (div_le_one₀ (by positivity)).2 (le_trans hη1 hden)
  have hMweight := weightedFringe_weightJets_uniform_fixed X N hrw
    hrw1 hg hmod hosc
  have hMw : 0 ≤ Mw := by simpa [Mw, N] using hMweight.1
  obtain ⟨p, hAnnulus, hActive⟩ :=
    weightedFringe_activeBins X array (hE i) hl hp admitted hν
  obtain ⟨rA, hrA, hAnnulusBall⟩ := weightedFringe_annulus_ball X p hAnnulus
  let bins : Finset ℤ := {p - 1, p, p + 1}
  have hStage : bandStage X.binNode j.val = true := by
    simp [bandStage]
    omega
  have hActive' : ∀ q ∈ bins,
      x₀ ∈ (X.rawPres (X.charge α) hν true q).extractDomain j.val := by
    intro q hq
    simpa [bins, hStage, x₀, Ti, PacketTest.input] using hActive q hq
  have hOpenBin : binModulus X.extension X.binNode x₀ ∈ binOpen p := by
    have hx := hAnnulus
    change complexOrdinaryPart x₀ ∈ X.extension.domain ∧
      binModulus X.extension X.binNode x₀ ∈ binOpen p at hx
    exact hx.2
  have hbin : ∀ q ∈ bins, binModulus X.extension X.binNode x₀ ∈ binRange q := by
    intro q hq
    have hqbound : p - 1 ≤ q ∧ q ≤ p + 1 := by
      simp only [bins, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq | hq | hq <;> subst q <;> omega
    exact binOpen_subset_binRange hqbound hOpenBin
  have hstage_prefix := hprefix
  simp [hStage] at hstage_prefix
  let ε : ℝ := min 1 ε₀
  let rE : ℝ := ε * Real.exp (-(c * s)) / (Cex * W) ^ d
  have hεe : 0 < ε := lt_min one_pos hε₀
  have hεe1 : ε ≤ 1 := min_le_left _ _
  have hrE : 0 < rE := by dsimp [rE]; positivity
  have hrE1 : rE ≤ 1 := by
    dsimp [rE]
    have hc0 : 0 ≤ c * s := mul_nonneg hc hs
    have hExp : Real.exp (-(c * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr hc0
    have hden : 1 ≤ (Cex * W) ^ d :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCex hW)
    apply (div_le_one₀ (by positivity)).2
    calc
      ε * Real.exp (-(c * s)) ≤ ε * 1 := mul_le_mul_of_nonneg_left hExp hεe.le
      _ ≤ 1 := by simpa using hεe1
      _ ≤ (Cex * W) ^ d := hden
  have hR₀ : 0 < ε₀ * Real.exp (-(c * s)) / (Cex * W) ^ d := by positivity
  have hrER₀ : rE ≤ ε₀ * Real.exp (-(c * s)) / (Cex * W) ^ d := by
    dsimp [rE, ε]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _))
      (pow_nonneg (mul_nonneg (le_trans zero_le_one hCex) (le_trans zero_le_one hW)) _)
  have hExtract : ∀ q ∈ bins,
      AnalyticOnNhd ℂ ((X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α)
        (Metric.ball x₀ rE) ∧
      (∀ y ∈ Metric.ball x₀ rE,
        ‖(X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α y‖ ≤
          Me * Real.exp (c * s)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α)
        (Metric.ball x₀ rE) ∧
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w
          ((X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α) x₀‖ ≤
            Me * Real.exp (c * s) * (((N : ℝ) + 1) / rE) ^ N := by
    intro q hq
    have hprefixData := hstage_prefix q W s hW hs x₀ (hActive' q hq)
      (hbin q hq) hscales hreal
    let P := X.pres (X.charge α) hν true q
    have hana₀ : AnalyticOnNhd ℂ (P.extract j.val j.isLt.le α)
        (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (Cex * W) ^ d)) :=
      hprefixData.1
    have hbnd₀ := hprefixData.2
    have hana : AnalyticOnNhd ℂ (P.extract j.val j.isLt.le α) (Metric.ball x₀ rE) :=
      hana₀.mono (Metric.ball_subset_ball hrER₀)
    have hbnd : ∀ y ∈ Metric.ball x₀ rE,
        ‖P.extract j.val j.isLt.le α y‖ ≤ Me * Real.exp (c * s) :=
      fun y hy => hbnd₀ y (Metric.ball_subset_ball hrER₀ hy)
    have hMeNonneg : 0 ≤ Me * Real.exp (c * s) := by positivity
    have hBundle := weightedFringe_cauchy_ball_bundle hR₀ hrE hrER₀ hrE1
      hana₀ hbnd₀ hMeNonneg N
    have hfun : (X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α =
        P.extract j.val j.isLt.le α := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hfun] using hBundle.1
    · intro y hy
      simpa only [hfun] using hbnd y hy
    · simpa only [hfun] using hBundle.2.1
    · intro w hw
      simpa only [hfun] using hBundle.2.2 w hw
  let rCommon : ℝ := min rA (min rw rE)
  have hrCommon : 0 < rCommon := by dsimp [rCommon]; positivity
  have hCommonA : rCommon ≤ rA := by dsimp [rCommon]; exact min_le_left _ _
  have hCommonW : rCommon ≤ rw := by
    dsimp [rCommon]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hCommonE : rCommon ≤ rE := by
    dsimp [rCommon]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hrCommon1 : rCommon ≤ 1 := by
    exact le_trans hCommonW hrw1
  let U : Set (ComplexSpace (n + k)) := Metric.ball x₀ rCommon
  have hU : IsOpen U := Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := Metric.mem_ball_self hrCommon
  have hAnnulusU : ∀ x ∈ U, x ∈ X.binAnnulus p := by
    intro x hx
    exact hAnnulusBall x (Metric.ball_subset_ball hCommonA hx)
  have hFcont : ∀ q ∈ bins,
      ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α) U := by
    intro q hq
    exact (hExtract q hq).2.2.1.mono (Metric.ball_subset_ball hCommonE)
  have hgcont : ContDiffOn ℝ (⊤ : ℕ∞) g
      (Metric.ball x₀ rw) :=
    (hg.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have hWcont : ∀ q ∈ bins,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) U := by
    intro q hq
    exact (weightedFringe_weight_contDiffOn X q hgcont hmod).mono
      (Metric.ball_subset_ball hCommonW)
  have hWjet : ∀ q ∈ bins, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ v.length →
        ‖complexIndependentJet w (fun x => (X.weight q x : ℂ)) x₀‖ ≤ Mw / rw ^ N := by
    intro q hq w hw
    exact (hMweight.2 q w (by simpa [N] using hw))
  have hFjet : ∀ q ∈ bins, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ v.length →
        ‖complexIndependentJet w
          ((X.rawPres (X.charge α) hν true q).extract j.val j.isLt.le α) x₀‖ ≤
            Me * Real.exp (c * s) * (((N : ℝ) + 1) / rE) ^ N := by
    intro q hq w hw
    exact (hExtract q hq).2.2.2 w (by simpa [N] using hw)
  have hcard : 1 ≤ bins.card := by
    have hne : bins.Nonempty := ⟨p, by simp [bins]⟩
    exact Nat.succ_le_iff.mpr (Finset.card_pos.mpr hne)
  obtain ⟨Gfac, hGpos, hGfac, hvalueLog⟩ :=
    weightedFringe_weightedValue_exp_bound_fixedB X (X.charge α) hν true
      j.val j.isLt.le α p v hU hx₀U hAnnulusU B Mw Me rw rE c s N (by rfl)
      hB hMweight.1 hMe hrw hrE hMul hWcont hFcont hWjet hFjet hcard
  have hWform : W = Real.exp ((Ti.path.referenceLog j z.re) + 1) := hWexp
  have hcs : 0 ≤ c * s := mul_nonneg hc hs
  have hAffine := weightedFringe_regular_product_log_affine B Mw Me η ε Cw Cex W c s
    (Ti.path.referenceLog j z.re) d N hη hη1 hεe hεe1 hCw hCex hWform
    hrw hrw1 hrE hrE1 hcs
  have hGbound : Real.log (max 1 Gfac) ≤ A₀ + cL * Ti.path.referenceLog j z.re + cs * s := by
    rw [hGfac]
    convert hAffine using 1 <;> dsimp [A₀, cL, cs, d, N] <;> ring_nf <;> ring
  have hAbs := hAbsorb (Ti.path.referenceLog j z.re) s Ti.geometry.sidePower
    hReadyLog Ti.geometry.sidePower_upper hs hbuffer
  have hvalueLog' : logPlusNorm (complexIndependentJet v
      (X.weightedValue (X.charge α) hν true j.val j.isLt.le α) x₀) ≤
      Real.log (max 1 Gfac) + Real.log 3 := by
    have hcard3 : bins.card = 3 := by
      have h₁ : p - 1 ∉ ({p, p + 1} : Finset ℤ) := by
        simp
        omega
      have h₂ : p ∉ ({p + 1} : Finset ℤ) := by simp
      rw [show bins = insert (p - 1) (insert p ({p + 1} : Finset ℤ)) by rfl]
      rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂]
      simp
    simpa [bins, hcard3, x₀, Ti] using hvalueLog
  have hfinish := weightedFringe_finish_envelope hGbound hAbs hvalueLog'
  have hjet := (X.weighted_jet_eq array (hE i) hl hp admitted).1 hν |>.2 v
  change logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet v z) ≤
    K * (((T.test i).geometry.determination sign j).scale j z).re
  have hfinishK : logPlusNorm (complexIndependentJet v
      (X.weightedValue (X.charge α) hν true j.val j.isLt.le α) x₀) ≤ K * s :=
    hfinish.trans (mul_le_mul_of_nonneg_right hK hs)
  rw [hjet]
  simpa [hStage, hsEq, x₀, Ti] using hfinishK

set_option maxHeartbeats 0 in
private theorem weightedFringe_requested_label_growth
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (l : Bool × PacketLabel m)
    (hl : l ∈ requestedMainLabels (X.plan array R').working)
    (hband : l.2.1.val < m) :
    EventuallyInThreshold T (fun K H => ∀ v,
      v ∈ (X.plan array R').working.derivatives.toList → ∀ i z,
      z ∈ ((T.test i).geometry.room l.1
        (⟨l.2.1.val, hband⟩ : Fin m)).fringe →
        z ∈ (E' i).domain l.1 ⟨(⟨l.2.1.val, hband⟩ : Fin m).castSucc, l.2.2⟩ →
      H.Ready (T.test i).path z.re →
      X.LabelWeighted array l.1 ⟨l.2.1.val, hband⟩ l.2.2 →
      logPlusNorm (((E' i).raw l.1
        ⟨(⟨l.2.1.val, hband⟩ : Fin m).castSucc, l.2.2⟩).jet v z) ≤
        K * (((T.test i).geometry.determination l.1
          (⟨l.2.1.val, hband⟩ : Fin m)).scale
            (⟨l.2.1.val, hband⟩ : Fin m) z).re) := by
  let j₀ : Fin m := ⟨l.2.1.val, hband⟩
  have hrepr : l = (l.1, ⟨j₀.castSucc, l.2.2⟩) := by
    apply Prod.ext rfl
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · rfl
  have hl' : (X.plan array R').working.RequestedMainLabel l.1 ⟨j₀.castSucc, l.2.2⟩ := by
    have asked := hl
    rw [hrepr] at asked
    exact mem_requestedMainLabels.mp asked
  by_cases hp : X.LabelWeighted array l.1 j₀ l.2.2
  · by_cases hν : 0 ≤ X.charge l.2.2
    · have hderivatives : EventuallyInThreshold T (fun K H => ∀ v,
          v ∈ (X.plan array R').working.derivatives.toList → ∀ i z,
          z ∈ ((T.test i).geometry.room l.1 j₀).fringe →
          z ∈ (E' i).domain l.1 ⟨j₀.castSucc, l.2.2⟩ →
          H.Ready (T.test i).path z.re →
          logPlusNorm (((E' i).raw l.1 ⟨j₀.castSucc, l.2.2⟩).jet v z) ≤
            K * (((T.test i).geometry.determination l.1 j₀).scale j₀ z).re) := by
        apply weightedFringe_eventuallyForallMem T
          (X.plan array R').working.derivatives.toList
          (fun v hv K H => ∀ i z,
            z ∈ ((T.test i).geometry.room l.1 j₀).fringe →
            z ∈ (E' i).domain l.1 ⟨j₀.castSucc, l.2.2⟩ →
            H.Ready (T.test i).path z.re →
            logPlusNorm (((E' i).raw l.1 ⟨j₀.castSucc, l.2.2⟩).jet v z) ≤
              K * (((T.test i).geometry.determination l.1 j₀).scale j₀ z).re)
        intro v hv
        have hv' : v ∈ (X.plan array R').working.derivatives :=
          Finset.mem_toList.mp hv
        by_cases hj : j₀ ≤ X.binNode
        · exact weightedFringe_pole_label_word_growth X array R' T seed E' hE hrooms
            l.1 j₀ l.2.2 hl' hp hν hj v hv'
        · have hjreg : X.binNode.val < j₀.val := by
            have hnot : ¬ j₀.val ≤ X.binNode.val := by
              intro hle
              apply hj
              exact Fin.le_iff_val_le_val.mpr hle
            omega
          exact weightedFringe_regular_label_word_growth X array R' T seed E' hE
            l.1 j₀ l.2.2 hl' hp hν hjreg v hv'
      rcases hderivatives with ⟨K₀, H₀, hExpr, hAll⟩
      refine ⟨K₀, H₀, hExpr, ?_⟩
      intro K H hK hKeep v hv i z hz admitted hready hweighted
      exact hAll K H hK hKeep v hv i z hz admitted hready
    · refine ⟨0, ⟨[]⟩, ?_, ?_⟩
      · intro e he
        simp at he
      · intro K H hK hKeep v hv i z hz admitted hready hweighted
        have hzero := (X.weighted_jet_eq array (hE i) hl' hp admitted).2 hν v
        have hscalePos : 0 < (((T.test i).geometry.determination l.1 j₀).scale j₀ z).re := by
          refine lt_of_lt_of_le ?_
            ((T.test i).geometry.retained_buffer l.1 j₀ j₀ z le_rfl hz.1)
          exact div_pos (Real.exp_pos _) (pow_pos (by
            linarith [(T.test i).geometry.reference_positive l.1 j₀ j₀ z.re hz.1.1]) _)
        rw [hzero]
        have hnonneg : 0 ≤ K * (((T.test i).geometry.determination l.1 j₀).scale j₀ z).re :=
          mul_nonneg hK hscalePos.le
        simpa [logPlusNorm] using hnonneg
  · refine ⟨0, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro K H hK hKeep v hv i z hz admitted hready hweighted
      exact (hp hweighted).elim

set_option maxHeartbeats 0 in
/-- Source: `08-mixed.tex:611–613,664–675`.

On the far fringe use the source pole-margin bound without the entering exceptional constant, with the same active-bin overlap and finite requested jets. The column-selection argument is not part of this fringe estimate.
Constants: finite request, common threshold and bound across the original family and all bins. -/
theorem MixedWeightedChart.weightedFringeGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i)):
    EventuallyInThreshold T (fun K H => RawFringeBoundOn T E' (X.LabelWeighted array) K H) := by
  let W := X.plan array R'
  let requestedLabels := (requestedMainLabels W.working).toList.filter (fun l => l.2.1.val < m)
  have hLabels : EventuallyInThreshold T (fun K H =>
      ∀ l (hl : l ∈ requestedLabels),
      ∀ v (hv : v ∈ W.working.derivatives.toList),
      ∀ i sign (j : Fin m) (α : Space j.val),
        (sign, ⟨j.castSucc, α⟩) = l → X.LabelWeighted array sign j α →
        ∀ z, z ∈ ((T.test i).geometry.room sign j).fringe →
        z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ →
          H.Ready (T.test i).path z.re →
          logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet v z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re) := by
    apply weightedFringe_eventuallyForallMem T requestedLabels
      (fun l hl K H => ∀ v (hv : v ∈ W.working.derivatives.toList),
        ∀ i sign (j : Fin m) (α : Space j.val),
          (sign, ⟨j.castSucc, α⟩) = l → X.LabelWeighted array sign j α →
          ∀ z, z ∈ ((T.test i).geometry.room sign j).fringe →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ →
            H.Ready (T.test i).path z.re →
            logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet v z) ≤
              K * (((T.test i).geometry.determination sign j).scale j z).re)
    intro l hl
    have hlparts := List.mem_filter.mp hl
    have hband : l.2.1.val < m := of_decide_eq_true hlparts.2
    rcases weightedFringe_requested_label_growth X array R' T seed E' hE hrooms l
        (Finset.mem_toList.mp hlparts.1) hband with ⟨K₀, H₀, hExpr, hlabelGrowth⟩
    refine ⟨K₀, H₀, hExpr, ?_⟩
    intro K H hK hKeep v hv i sign j α heq hp z hz admitted hready
    have hcomponents := weightedFringe_labelComponents hband heq.symm
    rcases hcomponents with ⟨hsign, hj, hα⟩
    subst sign
    subst j
    have hαeq : α = l.2.2 := eq_of_heq hα
    subst α
    exact hlabelGrowth K H hK hKeep v hv i z hz admitted hready hp
  rcases hLabels with ⟨K₀, H₀, hExpr, hAll⟩
  refine ⟨K₀, H₀, hExpr, ?_⟩
  intro K H hK hKeep
  unfold RawFringeBoundOn
  intro i sign j α hl hp v hv z hz admitted hready
  have hlList : (sign, ⟨j.castSucc, α⟩) ∈ requestedLabels := by
    apply List.mem_filter.mpr
    exact ⟨Finset.mem_toList.mpr (mem_requestedMainLabels.mpr hl), by simp⟩
  have hvList : v ∈ W.working.derivatives.toList := Finset.mem_toList.mpr hv
  exact hAll K H hK hKeep (sign, ⟨j.castSucc, α⟩) hlList v hvList
    i sign j α rfl hp z hz admitted hready

end Hilbert16.MixedLayers
