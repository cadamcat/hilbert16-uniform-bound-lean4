import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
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
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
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
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LogAbsorb
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

private theorem weightedBandGrowth_scaleStep_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[d + 1] 0) i =
        flagScaleStep F B X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

private theorem weightedBandGrowth_scale_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := by
    intro j
    exact weightedBandGrowth_scaleStep_stable F B X m j (by omega)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm

private theorem weightedBandGrowth_analyticAt_scaleStep (F : FlagSignature m k)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun q => (q.1, flagScaleStep F q.1.1 q.1.2 q.2)) q := by
  apply AnalyticAt.prod
  · exact analyticAt_fst
  · apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F q.1.1 q.1.2 q.2 i) q
    by_cases hi : i ∈ Set.range F.freeNode
    · have hX : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.1.2) q :=
        analyticAt_snd.comp analyticAt_fst
      have hXi := (analyticAt_pi_iff.mp hX) (Classical.choose hi)
      simpa [flagScaleStep, hi] using hXi
    · have hB : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.1.1) q :=
        analyticAt_fst.comp analyticAt_fst
      have hZ : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) q :=
        analyticAt_snd
      have hsum : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
            ∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) q :=
        Finset.analyticAt_fun_sum _ fun j _ =>
          analyticAt_const.mul ((analyticAt_pi_iff.mp hZ) j)
      have hdep : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
            Complex.exp ((∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) + q.1.1 i)) q := by
        exact (hsum.add ((analyticAt_pi_iff.mp hB) i)).cexp
      simpa [flagScaleStep, hi] using hdep

private theorem weightedBandGrowth_analyticAt_scaleStepIter (F : FlagSignature m k)
    (r : ℕ) (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ
      (fun z => (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] z) q := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change AnalyticAt ℂ (fun z => T^[r] z) q
  induction r with
  | zero =>
      change AnalyticAt ℂ id q
      exact analyticAt_id
  | succ r ih =>
      have heq : (fun z => T^[Nat.succ r] z) = fun z => T (T^[r] z) := by
        funext z
        exact Function.iterate_succ_apply' T r z
      rw [heq]
      exact (weightedBandGrowth_analyticAt_scaleStep F (T^[r] q)).comp ih

private theorem weightedBandGrowth_scaleTransitionIter_snd (F : FlagSignature m k)
    (r : ℕ) (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).2 =
      (flagScaleStep F p.1 p.2)^[r] 0 := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).2 = (flagScaleStep F p.1 p.2)^[r] 0
  have hfst : ∀ r, (T^[r] (p, (0 : ComplexSpace m))).1 = p := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [Function.iterate_succ_apply']
        simp only [T]
        exact ih
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [T]
      rw [hfst, ih]

private theorem weightedBandGrowth_analyticAt_scaleVector (F : FlagSignature m k)
    (p : ComplexSpace m × ComplexSpace k) :
    AnalyticAt ℂ (fun z : ComplexSpace m × ComplexSpace k =>
      flagScaleVector F z.1 z.2) p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  let embed : (ComplexSpace m × ComplexSpace k) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun z => (z, 0)
  have hembed : AnalyticAt ℂ embed p := by
    change AnalyticAt ℂ (fun z => (z, (0 : ComplexSpace m))) p
    exact analyticAt_id.prod analyticAt_const
  have hiter := weightedBandGrowth_analyticAt_scaleStepIter F m (p, (0 : ComplexSpace m))
  have hcompMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) p :=
    AnalyticAt.comp
      (g := fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q)
      (f := embed) (x := p) hiter hembed
  have hcompEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) =
        (fun z => T^[m] (z, 0)) := by
    funext z
    rfl
  have hcomp : AnalyticAt ℂ (fun z => T^[m] (z, 0)) p := by
    rw [← hcompEq]
    exact hcompMap
  have houtMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) p := analyticAt_snd.comp hcomp
  have houtEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) = (fun z => (T^[m] (z, 0)).2) := by
    funext z
    rfl
  have hout : AnalyticAt ℂ (fun z => (T^[m] (z, 0)).2) p := by
    rw [← houtEq]
    exact houtMap
  have heq : (fun z : ComplexSpace m × ComplexSpace k => (T^[m] (z, 0)).2) =
      fun z => flagScaleVector F z.1 z.2 := by
    funext z
    simpa [flagScaleVector] using weightedBandGrowth_scaleTransitionIter_snd F m z
  rw [← heq]
  exact hout

private theorem weightedBandGrowth_analyticAt_complexOrdinaryPart
    (x : ComplexSpace (n + k)) : AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

private theorem weightedBandGrowth_analyticAt_complexFreePart
    (x : ComplexSpace (n + k)) : AnalyticAt ℂ complexFreePart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x

private theorem weightedBandGrowth_analyticAt_flagScales (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  have hbackground : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w)
      (complexOrdinaryPart x) := by
    apply analyticAt_pi_iff.mpr
    intro l
    exact E.background_analytic l _ hx
  have hinput : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) x :=
    (hbackground.comp (weightedBandGrowth_analyticAt_complexOrdinaryPart x)).prod
      (weightedBandGrowth_analyticAt_complexFreePart x)
  let z₀ : ComplexSpace m × ComplexSpace k :=
    (E.background (complexOrdinaryPart x), complexFreePart x)
  have hscaleMap : AnalyticAt ℂ
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) x :=
    AnalyticAt.comp
      (g := fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2)
      (f := fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) (x := x)
      (weightedBandGrowth_analyticAt_scaleVector F z₀) hinput
  have hscaleEq :
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) =
        (fun z : ComplexSpace (n + k) =>
          flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) := by
    funext z
    rfl
  have hscale : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) x := by
    rw [← hscaleEq]
    exact hscaleMap
  simpa [flagScales] using hscale

private theorem weightedBandGrowth_analyticAt_weightLog (X : MixedWeightedChart word A)
    (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ X.baseExtension.domain) :
    AnalyticAt ℂ
      (fun y => (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode) x := by
  have hs := weightedBandGrowth_analyticAt_flagScales X.baseExtension x hx
  have hsum : AnalyticAt ℂ
      (fun y : ComplexSpace (n + k) =>
        ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) x :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hs) l)
  have hbg : AnalyticAt ℂ
      (fun y => X.baseExtension.background (complexOrdinaryPart y) X.binNode) x :=
    (X.baseExtension.background_analytic X.binNode _ hx).comp
      (weightedBandGrowth_analyticAt_complexOrdinaryPart x)
  exact hsum.add hbg

private theorem weightedBandGrowth_analyticOnNhd_weightLog
    (X : MixedWeightedChart word A) :
    AnalyticOnNhd ℂ
      (fun y => (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode)
      {y | complexOrdinaryPart y ∈ X.baseExtension.domain} := by
  intro y hy
  exact weightedBandGrowth_analyticAt_weightLog X y hy

private theorem weightedBandGrowth_binModulus_eq_exp
    (X : MixedWeightedChart word A) (y : ComplexSpace (n + k)) :
    binModulus X.extension X.binNode y = Real.exp
      ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode).re := by
  have hdep := weightedBandGrowth_scale_dependent F
    (X.baseExtension.background (complexOrdinaryPart y)) (complexFreePart y) X.bin_dependent
  have hdep' : flagScales X.baseExtension y X.binNode = Complex.exp
      ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode) := by
    simpa [flagScales] using hdep
  rw [show binModulus X.extension X.binNode y =
      ‖flagScales X.extension y X.binNode‖ by rfl,
    show flagScales X.extension y X.binNode = flagScales X.baseExtension y X.binNode by rfl,
    hdep']
  exact Complex.norm_exp _

private theorem weightedBandGrowth_binRange_of_logMotion
    (X : MixedWeightedChart word A) (p : ℤ) (x₀ x : ComplexSpace (n + k))
    (g : ComplexSpace (n + k) → ℂ)
    (hmod₀ : binModulus X.extension X.binNode x₀ = Real.exp (g x₀).re)
    (hmod : binModulus X.extension X.binNode x = Real.exp (g x).re)
    (hbin₀ : binModulus X.extension X.binNode x₀ ∈ binOpen p)
    (hmotion : ‖g x - g x₀‖ ≤ Real.log 2) :
    binModulus X.extension X.binNode x ∈ binRange p := by
  have hre : |(g x).re - (g x₀).re| ≤ Real.log 2 := by
    have h := Complex.abs_re_le_norm (g x - g x₀)
    simpa only [Complex.sub_re] using h.trans hmotion
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hloExp : Real.exp ((g x₀).re - Real.log 2) ≤ Real.exp (g x).re :=
    Real.exp_le_exp.mpr (by have := (abs_le.mp hre).1; linarith)
  have hhiExp : Real.exp (g x).re ≤ Real.exp ((g x₀).re + Real.log 2) :=
    Real.exp_le_exp.mpr (by have := (abs_le.mp hre).2; linarith)
  have hloMul : binModulus X.extension X.binNode x₀ / 2 ≤
      binModulus X.extension X.binNode x := by
    rw [hmod₀, hmod]
    calc
      Real.exp (g x₀).re / 2 = Real.exp ((g x₀).re - Real.log 2) := by
        rw [Real.exp_sub, hexp2]
      _ ≤ Real.exp (g x).re := hloExp
  have hhiMul : binModulus X.extension X.binNode x ≤
      2 * binModulus X.extension X.binNode x₀ := by
    rw [hmod₀, hmod]
    calc
      Real.exp (g x).re ≤ Real.exp ((g x₀).re + Real.log 2) := hhiExp
      _ = 2 * Real.exp (g x₀).re := by rw [Real.exp_add, hexp2]; ring
  change (2 : ℝ) ^ (p - 1) < binModulus X.extension X.binNode x₀ ∧
      binModulus X.extension X.binNode x₀ < (2 : ℝ) ^ (p + 1) at hbin₀
  have hloPow : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ (p - 1) / 2 := by
    rw [show p - 2 = (p - 1) - 1 by omega, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hhiPow : (2 : ℝ) ^ (p + 2) = 2 * (2 : ℝ) ^ (p + 1) := by
    rw [show p + 2 = (p + 1) + 1 by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  change (2 : ℝ) ^ (p - 2) ≤ binModulus X.extension X.binNode x ∧
      binModulus X.extension X.binNode x ≤ (2 : ℝ) ^ (p + 2)
  constructor
  · rw [hloPow]
    calc
      (2 : ℝ) ^ (p - 1) / 2 ≤ binModulus X.extension X.binNode x₀ / 2 := by
        exact (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (0 : ℝ) < 2)).2 (by nlinarith [hbin₀.1.le])
      _ ≤ binModulus X.extension X.binNode x := hloMul
  · rw [hhiPow]
    exact hhiMul.trans (mul_le_mul_of_nonneg_left hbin₀.2.le (by norm_num))

private noncomputable def weightedBandGrowth_wordsOfLengthAtMost {d : ℕ} (N : ℕ) :
    Finset (List (ComplexDerivativeSlot d)) :=
  (List.finite_length_le (ComplexDerivativeSlot d) N).toFinset

private theorem weightedBandGrowth_uniformWeightJetBound
    (X : MixedWeightedChart word A) (N : ℕ) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (v : List (ComplexDerivativeSlot (n + k))), v.length ≤ N →
      ∀ (p : ℤ) (x₀ : ComplexSpace (n + k)) (r : ℝ)
        (g : ComplexSpace (n + k) → ℂ),
        0 < r → r ≤ 1 → AnalyticOnNhd ℂ g (Metric.ball x₀ r) →
        (∀ x ∈ Metric.ball x₀ r,
          binModulus X.extension X.binNode x = Real.exp (g x).re) →
        (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) →
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ Cw / r ^ N := by
  classical
  let Vs := weightedBandGrowth_wordsOfLengthAtMost (d := n + k) N
  have hVs : Vs.Nonempty := by
    refine ⟨[], ?_⟩
    simp [Vs, weightedBandGrowth_wordsOfLengthAtMost]
  let CwOf := fun v : List (ComplexDerivativeSlot (n + k)) =>
    Classical.choose (X.weight_jet_bound v)
  have hCwOf : ∀ v, 0 ≤ CwOf v ∧
      ∀ (p : ℤ) (x₀ : ComplexSpace (n + k)) (r : ℝ)
        (g : ComplexSpace (n + k) → ℂ),
        0 < r → r ≤ 1 → AnalyticOnNhd ℂ g (Metric.ball x₀ r) →
        (∀ x ∈ Metric.ball x₀ r,
          binModulus X.extension X.binNode x = Real.exp (g x).re) →
        (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) →
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤
          CwOf v / r ^ v.length := by
    intro v
    exact Classical.choose_spec (X.weight_jet_bound v)
  let Cw := Vs.sup' hVs CwOf
  have hCw_nonneg : 0 ≤ Cw := by
    have hnil : [] ∈ Vs := by simp [Vs, weightedBandGrowth_wordsOfLengthAtMost]
    exact le_trans ((hCwOf ([] : List (ComplexDerivativeSlot (n + k)))).1)
      (Finset.le_sup' CwOf hnil)
  refine ⟨Cw, hCw_nonneg, ?_⟩
  intro v hv p x₀ r g hr hr1 hga hmod hosc
  have hvSet : v ∈ Vs := by
    simp [Vs, weightedBandGrowth_wordsOfLengthAtMost, hv]
  have hCvw : CwOf v ≤ Cw := Finset.le_sup' CwOf hvSet
  have hraw := (hCwOf v).2 p x₀ r g hr hr1 hga hmod hosc
  have hpow : r ^ N ≤ r ^ v.length := pow_le_pow_of_le_one hr.le hr1 hv
  have hfirst : CwOf v / r ^ v.length ≤ Cw / r ^ v.length :=
    div_le_div_of_nonneg_right hCvw (pow_nonneg hr.le _)
  have hsecond : Cw / r ^ v.length ≤ Cw / r ^ N :=
    div_le_div_of_nonneg_left hCw_nonneg (pow_pos hr N) hpow
  exact hraw.trans (hfirst.trans hsecond)

private theorem weightedBandGrowth_continuous_complexOrdinaryPart :
    Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

private theorem weightedBandGrowth_isOpenBinAnnulus
    (X : MixedWeightedChart word A) (p : ℤ) : IsOpen (X.binAnnulus p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change complexOrdinaryPart x ∈ X.extension.domain ∧
    binModulus X.extension X.binNode x ∈ binOpen p at hx
  have hOrd : {y : ComplexSpace (n + k) | complexOrdinaryPart y ∈ X.extension.domain} ∈ 𝓝 x :=
    (X.extension.domain_open.preimage weightedBandGrowth_continuous_complexOrdinaryPart).mem_nhds
      hx.1
  have hsc := weightedBandGrowth_analyticAt_flagScales X.extension x hx.1
  have hscaleAt : ContinuousAt (fun y : ComplexSpace (n + k) =>
      flagScales X.extension y X.binNode) x :=
    ((analyticAt_pi_iff.mp hsc) X.binNode).continuousAt
  have hmodAt : ContinuousAt (fun y : ComplexSpace (n + k) =>
      binModulus X.extension X.binNode y) x := by
    change ContinuousAt (fun y => ‖flagScales X.extension y X.binNode‖) x
    exact continuous_norm.continuousAt.comp hscaleAt
  have hBin : binOpen p ∈ 𝓝 (binModulus X.extension X.binNode x) :=
    isOpen_Ioo.mem_nhds hx.2
  have hPre := hmodAt.preimage_mem_nhds hBin
  filter_upwards [hOrd, hPre] with y hOrd hPre
  exact ⟨hOrd, hPre⟩

private theorem weightedBandGrowth_contDiffWeightOnBinAnnulus
    (X : MixedWeightedChart word A) (q p : ℤ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) (X.binAnnulus p) := by
  intro x hx
  change complexOrdinaryPart x ∈ X.extension.domain ∧
    binModulus X.extension X.binNode x ∈ binOpen p at hx
  have hxbase : complexOrdinaryPart x ∈ X.baseExtension.domain := by
    have hxext := hx.1
    have hxrestrict : complexOrdinaryPart x ∈ X.baseExtension.domain ∧
        complexOrdinaryPart x ∈ Metric.ball (complexify b) X.radius := by
      simpa [MixedWeightedChart.extension, FlagChartExtension.restrict] using hxext
    exact hxrestrict.1
  have hlog := weightedBandGrowth_analyticAt_weightLog X x hxbase
  have hlogRe : AnalyticAt ℝ
      (fun y => ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode).re) x := by
    exact (Complex.reCLM.analyticAt _).comp (hlog.restrictScalars (𝕜 := ℝ))
  have hmodAt : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : ComplexSpace (n + k) => binModulus X.extension X.binNode y) x := by
    rw [show (fun y : ComplexSpace (n + k) => binModulus X.extension X.binNode y) =
      fun y => Real.exp (((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode).re) by
        funext y
        exact weightedBandGrowth_binModulus_eq_exp X y]
    exact (analyticAt_rexp.comp hlogRe).contDiffAt
  have hmodpos : 0 < binModulus X.extension X.binNode x := by
    exact lt_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) (p - 1)) hx.2.1
  have hbinAt : ContDiffAt ℝ (⊤ : ℕ∞) (binWeight q)
      (binModulus X.extension X.binNode x) :=
    (contDiffOn_binWeight q).contDiffAt (isOpen_Ioi.mem_nhds hmodpos)
  have hweightAt : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : ComplexSpace (n + k) => binWeight q (binModulus X.extension X.binNode y)) x :=
    hbinAt.comp x hmodAt
  have hcastAt : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : ComplexSpace (n + k) =>
        Complex.ofRealCLM (binWeight q (binModulus X.extension X.binNode y))) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hweightAt
  simpa [MixedWeightedChart.weight] using hcastAt.contDiffWithinAt

private theorem weightedBandGrowth_background_lipschitz
    (X : MixedWeightedChart word A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ComplexSpace n,
      x ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) →
      y ∈ Metric.ball (fun q => (b q : ℂ)) (2 * X.radius) →
      ∀ l : Fin m,
        ‖X.baseExtension.background y l - X.baseExtension.background x l‖ ≤
          L * ‖y - x‖ := by
  classical
  let center : ComplexSpace n := fun q => (b q : ℂ)
  let U : Set (ComplexSpace n) := Metric.ball center (4 * X.radius)
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hUsub : U ⊆ X.baseExtension.domain := by
    intro q hq
    exact (X.ball_inside hq).1.1.1
  have hclosedsub : Metric.closedBall center (3 * X.radius) ⊆ U := by
    intro q hq
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_closedBall.mp hq
    have hR : 0 < X.radius := X.radius_pos
    have : dist q center ≤ 3 * X.radius := hdist
    linarith
  have hcompact : IsCompact (Metric.closedBall center (3 * X.radius)) :=
    isCompact_closedBall center (3 * X.radius)
  let f : Fin m → ComplexSpace n → ℂ := fun l q => X.baseExtension.background q l
  have hfcont : ∀ l, ContinuousOn (f l) (Metric.closedBall center (3 * X.radius)) := by
    intro l
    exact ((X.baseExtension.background_analytic l).continuousOn.mono hUsub).mono hclosedsub
  have hcf : ∀ l : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (f l) U := by
    intro l
    exact ((AnalyticOnNhd.restrictScalars (𝕜 := ℝ)
      (X.baseExtension.background_analytic l)).mono hUsub).contDiffOn_of_completeSpace
  have hfd : ∀ l : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (f l)) U := by
    intro l
    exact (hcf l).fderiv_of_isOpen hUopen (by simp)
  let Lof : Fin m → ℝ := fun l => max 0 (Classical.choose
    (hcompact.exists_bound_of_continuousOn
      ((hfd l).continuousOn.norm.mono hclosedsub)))
  have hLof : ∀ l q, q ∈ Metric.closedBall center (3 * X.radius) →
      ‖fderiv ℝ (f l) q‖ ≤ Lof l := by
    intro l q hq
    have hbound := Classical.choose_spec
      (hcompact.exists_bound_of_continuousOn ((hfd l).continuousOn.norm.mono hclosedsub)) q hq
    have hnonneg : 0 ≤ ‖fderiv ℝ (f l) q‖ := norm_nonneg _
    have hbound' : ‖fderiv ℝ (f l) q‖ ≤
        Classical.choose (hcompact.exists_bound_of_continuousOn
          ((hfd l).continuousOn.norm.mono hclosedsub)) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbound
    exact hbound'.trans (le_max_right 0 _)
  let L : ℝ := ∑ l : Fin m, Lof l
  have hL : 0 ≤ L := Finset.sum_nonneg fun l _ => le_max_left 0 _
  have hcomponent : ∀ l x y, x ∈ Metric.ball center (2 * X.radius) →
      y ∈ Metric.ball center (2 * X.radius) →
      ‖f l y - f l x‖ ≤ Lof l * ‖y - x‖ := by
    intro l x y hx hy
    have hdiff : ∀ q, q ∈ Metric.ball center (2 * X.radius) → DifferentiableAt ℝ (f l) q := by
      intro q hq
      have hqU : q ∈ U := by
        apply Metric.mem_ball.mpr
        have hdist := Metric.mem_ball.mp hq
        change dist q center < 4 * X.radius
        linarith [X.radius_pos]
      exact (hcf l).contDiffAt (hUopen.mem_nhds hqU) |>.differentiableAt (by simp)
    have hderivBound : ∀ q, q ∈ Metric.ball center (2 * X.radius) →
        ‖fderiv ℝ (f l) q‖ ≤ Lof l := by
      intro q hq
      apply hLof l q
      apply Metric.mem_closedBall.mpr
      have hdist := Metric.mem_ball.mp hq
      change dist q center ≤ 3 * X.radius
      linarith [X.radius_pos]
    exact (convex_ball center (2 * X.radius)).norm_image_sub_le_of_norm_fderiv_le
      hdiff hderivBound hx hy
  have hsingle : ∀ l, Lof l ≤ L := by
    intro l
    change Lof l ≤ ∑ q : Fin m, Lof q
    apply Finset.single_le_sum
    · intro q hq
      dsimp [Lof]
      exact le_max_left 0 _
    · exact Finset.mem_univ l
  refine ⟨L, hL, ?_⟩
  intro x y hx hy l
  calc
    ‖X.baseExtension.background y l - X.baseExtension.background x l‖
        = ‖f l y - f l x‖ := rfl
    _ ≤ Lof l * ‖y - x‖ := hcomponent l x y hx hy
    _ ≤ L * ‖y - x‖ := mul_le_mul_of_nonneg_right (hsingle l) (norm_nonneg _)

private theorem weightedBandGrowth_ordinaryPart_lipschitz
    (x y : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart y - complexOrdinaryPart x‖ ≤ ‖y - x‖ := by
  have heq : complexOrdinaryPart y - complexOrdinaryPart x =
      complexOrdinaryPart (y - x) := by
    funext q
    simp [complexOrdinaryPart]
  rw [heq, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro q
  exact norm_le_pi_norm (y - x) (Fin.castAdd k q)

private theorem weightedBandGrowth_weightLog_oscillation
    (X : MixedWeightedChart word A) (j : Fin m) (hbin : j.val < X.binLimit)
    : ∃ Cpt ε : ℝ, 1 ≤ Cpt ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ (x₀ : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
        complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) X.radius →
        (∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
        ∀ y : ComplexSpace (n + k), ‖y - x₀‖ < ε / (Cpt * W) ^ (m + 1) →
      ‖(∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
          flagScales X.baseExtension y l +
            X.baseExtension.background (complexOrdinaryPart y) X.binNode) -
        (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
          flagScales X.baseExtension x₀ l +
            X.baseExtension.background (complexOrdinaryPart x₀) X.binNode)‖ ≤ Real.log 2 := by
  classical
  obtain ⟨Cpt, hCpt, hmotion⟩ := X.point_motion
  obtain ⟨Lbg, hLbg, hbg⟩ := weightedBandGrowth_background_lipschitz X
  let coeffSum : ℝ := ∑ l : Fin m, |F.coefficient X.binNode l|
  let ε : ℝ := Real.log 2 / (coeffSum + Lbg + 1)
  have hε : 0 < ε := by dsimp [ε, coeffSum]; positivity
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hε1 : ε ≤ 1 := by
    have hcoef : 0 ≤ coeffSum := by dsimp [coeffSum]; positivity
    have hL : 0 ≤ Lbg := hLbg
    dsimp [ε]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  refine ⟨Cpt, ε, hCpt, hε, hε1, ?_⟩
  intro x₀ W hW hOrd hscales y hy
  have hden : 1 ≤ (Cpt * W) ^ (m + 1) := by
    have hprod : 1 ≤ Cpt * W := by
      exact one_le_mul_of_one_le_of_one_le hCpt hW
    exact one_le_pow₀ hprod
  have hpt := hmotion j W ε hW hε hε1 x₀ y hOrd (by
      simpa [MixedWeightedChart.extension, FlagChartExtension.restrict, flagScales] using hscales) hy
  have hOrdY : complexOrdinaryPart y ∈ Metric.ball
      (fun q => (b q : ℂ)) (3 / 2 * X.radius) := hpt.2.1
  have hOrdX₂ : complexOrdinaryPart x₀ ∈ Metric.ball
      (fun q => (b q : ℂ)) (2 * X.radius) := by
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_ball.mp hOrd
    change dist (complexOrdinaryPart x₀) (fun q => (b q : ℂ)) < 2 * X.radius
    exact lt_of_lt_of_le hdist (by nlinarith [X.radius_pos])
  have hOrdY₂ : complexOrdinaryPart y ∈ Metric.ball
      (fun q => (b q : ℂ)) (2 * X.radius) := by
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_ball.mp hOrdY
    change dist (complexOrdinaryPart y) (fun q => (b q : ℂ)) < 2 * X.radius
    exact lt_of_lt_of_le hdist (by nlinarith [X.radius_pos])
  have hscaleDiff : ∀ l : Fin m, j ≤ l →
      ‖flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l‖ ≤ ε := by
    intro l hj
    simpa [MixedWeightedChart.extension, FlagChartExtension.restrict, flagScales] using
      hpt.2.2.2.2 l hj
  have hrowCoeff : ∀ l : Fin m,
      ‖(F.coefficient X.binNode l : ℂ) *
          (flagScales X.baseExtension y l - flagScales X.baseExtension x₀ l)‖ ≤
        |F.coefficient X.binNode l| * ε := by
    intro l
    by_cases hzero : F.coefficient X.binNode l = 0
    · simp [hzero]
    · have hjl : j ≤ l := by
        by_contra hnot
        have hval : l.val < j.val := Fin.not_le.mp hnot
        exact hzero (X.bin_row_later l (by omega))
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hscaleDiff l hjl) (abs_nonneg _)
  have hsumDiff : ‖(∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
      flagScales X.baseExtension y l) -
        ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
          flagScales X.baseExtension x₀ l‖ ≤ coeffSum * ε := by
    rw [← Finset.sum_sub_distrib]
    calc
      ‖∑ l : Fin m, ((F.coefficient X.binNode l : ℂ) *
          flagScales X.baseExtension y l -
            (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l)‖
          ≤ ∑ l : Fin m, ‖(F.coefficient X.binNode l : ℂ) *
              flagScales X.baseExtension y l -
                (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l‖ :=
            norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |F.coefficient X.binNode l| * ε :=
            Finset.sum_le_sum fun l _ => by
              simpa [mul_sub] using hrowCoeff l
      _ = coeffSum * ε := by simp [coeffSum, Finset.sum_mul]
  have hbgDiff := hbg (complexOrdinaryPart x₀) (complexOrdinaryPart y) hOrdX₂ hOrdY₂ X.binNode
  have hordDiff : ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ ≤ ‖y - x₀‖ := by
    calc
      ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ =
          ‖complexOrdinaryPart x₀ - complexOrdinaryPart y‖ := by rw [norm_sub_rev]
      _ ≤ ‖x₀ - y‖ := weightedBandGrowth_ordinaryPart_lipschitz y x₀
      _ = ‖y - x₀‖ := by rw [norm_sub_rev]
  have hyε : ‖y - x₀‖ ≤ ε := by
    exact le_trans hy.le (div_le_self hε.le hden)
  have hbgDiff' : ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
      X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ ≤ Lbg * ε := by
    exact le_trans hbgDiff (mul_le_mul_of_nonneg_left (le_trans hordDiff hyε) hLbg)
  have hcoeffsum : 0 ≤ coeffSum := by dsimp [coeffSum]; positivity
  have htotal : (coeffSum + Lbg) * ε ≤ Real.log 2 := by
    have hdenpos : 0 < coeffSum + Lbg + 1 := by positivity
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [ε]
    rw [show (coeffSum + Lbg) * (Real.log 2 / (coeffSum + Lbg + 1)) =
      (coeffSum + Lbg) * Real.log 2 / (coeffSum + Lbg + 1) by ring]
    apply (div_le_iff₀ (by positivity)).2
    have hsum : 0 ≤ coeffSum + Lbg := add_nonneg hcoeffsum hLbg
    nlinarith [hlog2pos]
  have hsplit :
      (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode -
        ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l) +
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) =
        ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
          ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l) +
        (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) := by abel
  rw [hsplit]
  calc
    ‖((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
        ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l) +
      (X.baseExtension.background (complexOrdinaryPart y) X.binNode -
        X.baseExtension.background (complexOrdinaryPart x₀) X.binNode)‖
      ≤ ‖(∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) -
          ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension x₀ l‖ +
        ‖X.baseExtension.background (complexOrdinaryPart y) X.binNode -
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ := norm_add_le _ _
    _ ≤ coeffSum * ε + Lbg * ε := add_le_add hsumDiff hbgDiff'
    _ = (coeffSum + Lbg) * ε := by ring
    _ ≤ Real.log 2 := htotal

private theorem weightedBandGrowth_jet_eqOn_open {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hfg : EqOn f g U) :
    ∀ (v : List (ComplexDerivativeSlot d)) (x : ComplexSpace d), x ∈ U →
      complexIndependentJet v f x = complexIndependentJet v g x := by
  intro v
  induction v with
  | nil =>
      intro x hx
      exact hfg hx
  | cons slot v ih =>
      intro x hx
      have hnear : complexIndependentJet v f =ᶠ[𝓝 x] complexIndependentJet v g := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      simp only [complexIndependentJet]
      rw [hnear.fderiv_eq]

private theorem weightedBandGrowth_jet_smooth {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∀ v : List (ComplexDerivativeSlot d),
      ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet v f) U := by
  intro v
  induction v with
  | nil => exact hf
  | cons slot v ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem weightedBandGrowth_jet_finsum {d : ℕ} {ι : Type}
    (S : Finset ι) (f : ι → ComplexSpace d → ℂ) (U : Set (ComplexSpace d))
    (hU : IsOpen U) (hsmooth : ∀ a, a ∈ S → ContDiffOn ℝ (⊤ : ℕ∞) (f a) U) :
    ∀ (v : List (ComplexDerivativeSlot d)) (x : ComplexSpace d), x ∈ U →
      complexIndependentJet v (fun y => ∑ a ∈ S, f a y) x =
        ∑ a ∈ S, complexIndependentJet v (f a) x := by
  intro v
  induction v with
  | nil =>
      intro x hx
      rfl
  | cons slot v ih =>
      intro x hx
      have hnear : complexIndependentJet v (fun y => ∑ a ∈ S, f a y) =ᶠ[𝓝 x]
          fun y => ∑ a ∈ S, complexIndependentJet v (f a) y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hdiff : ∀ a ∈ S, DifferentiableAt ℝ (complexIndependentJet v (f a)) x := by
        intro a ha
        exact ((weightedBandGrowth_jet_smooth hU (hsmooth a ha) v).contDiffAt
          (hU.mem_nhds hx)).differentiableAt (by simp)
      obtain ⟨j, imaginary⟩ := slot
      simp only [complexIndependentJet]
      rw [hnear.fderiv_eq, fderiv_fun_sum hdiff]
      exact sum_apply _ _ _

private theorem weightedBandGrowth_realTaylor_tail_bound {N : ℕ}
    {reference : ℝ → ℂ} {u v M : ℝ}
    (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ M) :
    ‖realTaylor N reference u v - reference u‖ ≤
      ∑ h ∈ Finset.range N, |v| ^ (h + 1) * M := by
  have heq : realTaylor N reference u v - reference u =
      ∑ h ∈ Finset.range N,
        (Complex.I * (v : ℂ)) ^ (h + 1) / ((h + 1).factorial : ℂ) *
          realJet (h + 1) reference u := by
    unfold realTaylor
    rw [Finset.sum_range_succ']
    simp [realJet]
  rw [heq]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h hh
  have hfac : (1 : ℝ) ≤ (h + 1).factorial := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (h + 1))
  have hcoeff : |v| ^ (h + 1) / ((h + 1).factorial : ℝ) ≤ |v| ^ (h + 1) :=
    div_le_self (pow_nonneg (abs_nonneg _) _) hfac
  have hj := hjet (h + 1) (by have := Finset.mem_range.mp hh; omega)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hjet 0 (Nat.zero_le _))
  have hnorm : ‖(Complex.I * (v : ℂ)) ^ (h + 1) /
        ((h + 1).factorial : ℂ) * realJet (h + 1) reference u‖ =
      (|v| ^ (h + 1) / ((h + 1).factorial : ℝ)) *
        ‖realJet (h + 1) reference u‖ := by
    simp [Complex.norm_I]
  rw [hnorm]
  calc
    (|v| ^ (h + 1) / ((h + 1).factorial : ℝ)) *
        ‖realJet (h + 1) reference u‖ ≤
      (|v| ^ (h + 1) / ((h + 1).factorial : ℝ)) * M :=
        mul_le_mul_of_nonneg_left hj
          (div_nonneg (pow_nonneg (abs_nonneg v) _) (by positivity))
    _ ≤ |v| ^ (h + 1) * M := mul_le_mul_of_nonneg_right hcoeff hM

private theorem weightedBandGrowth_background_imaginary
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι) (i : ι)
    (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hheight : |z.im| ≤ 1) (l : Fin m) :
    |(((T.test i).geometry.determination sign j).background z l).im| ≤
      (((X.plan array R').working.taylorOrder : ℝ) + 1) * T.commonBound * |z.im| := by
  let N := (X.plan array R').working.taylorOrder
  let B := T.backgroundControl i sign j l
  have hdomain : z ∈ B.domain := T.background_domain i sign j l ⟨hz, (T.test i).cut_le_re_of_mem_room hz⟩
  have hsplit : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have hjet : ∀ q, q ≤ N → ‖realJet q B.reference z.re‖ ≤ T.commonBound := by
    intro q hq
    exact (B.real_jet_bound q (by omega) z.re ⟨z.im, by rw [hsplit]; exact hdomain⟩).trans
      (T.background_bound i sign j l)
  have hrefEq : B.reference = fun u =>
      ((T.test i).path.referenceBackground u l : ℂ) := by
    funext u
    exact T.background_reference i sign j l u
  have href : (B.reference z.re).im = 0 := by rw [hrefEq]; simp
  have hdomain' : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ B.domain := by
    rw [hsplit]
    exact hdomain
  have hcomp := B.comparison 0 (Nat.zero_le _) z.re z.im hdomain'
  have herr : ‖B.value z - realTaylor N B.reference z.re z.im‖ ≤
      B.constant * |z.im| ^ (N + 1) := by
    simpa [N, realJet, hsplit] using hcomp
  have hpow : |z.im| ^ (N + 1) ≤ |z.im| :=
    pow_le_of_le_one (abs_nonneg _) hheight (by omega)
  have herr' : ‖B.value z - realTaylor N B.reference z.re z.im‖ ≤
      T.commonBound * |z.im| := by
    calc
      ‖B.value z - realTaylor N B.reference z.re z.im‖ ≤
          B.constant * |z.im| := herr.trans
            (mul_le_mul_of_nonneg_left hpow B.constant_positive.le)
      _ ≤ T.commonBound * |z.im| :=
        mul_le_mul_of_nonneg_right (T.background_bound i sign j l) (abs_nonneg _)
  have htaylorNorm := weightedBandGrowth_realTaylor_tail_bound
    (N := N) (reference := B.reference) (u := z.re) (v := z.im)
    (M := T.commonBound) (fun q hq => hjet q (by omega))
  have htaylorImag : |(realTaylor N B.reference z.re z.im).im| ≤
      (N : ℝ) * T.commonBound * |z.im| := by
    have himEq : (realTaylor N B.reference z.re z.im).im =
        (realTaylor N B.reference z.re z.im - B.reference z.re).im := by
      simp [href]
    rw [himEq]
    calc
      |(realTaylor N B.reference z.re z.im - B.reference z.re).im|
          ≤ ‖realTaylor N B.reference z.re z.im - B.reference z.re‖ :=
            Complex.abs_im_le_norm _
      _ ≤ ∑ q ∈ Finset.range N, |z.im| ^ (q + 1) * T.commonBound := htaylorNorm
      _ ≤ ∑ q ∈ Finset.range N, |z.im| * T.commonBound := by
        apply Finset.sum_le_sum
        intro q hq
        have hqpow : |z.im| ^ (q + 1) ≤ |z.im| :=
          pow_le_of_le_one (abs_nonneg _) hheight (by omega)
        exact mul_le_mul_of_nonneg_right hqpow T.commonBound_positive.le
      _ = (N : ℝ) * T.commonBound * |z.im| := by
        simp [Finset.sum_mul, Finset.sum_const, Finset.card_range]
        ring
  have him : (B.value z).im =
      (B.value z - realTaylor N B.reference z.re z.im).im +
        (realTaylor N B.reference z.re z.im).im := by
    simp
  have himControl : |(B.value z).im| ≤
      T.commonBound * |z.im| + (N : ℝ) * T.commonBound * |z.im| := by
    rw [him]
    calc
      |(B.value z - realTaylor N B.reference z.re z.im).im +
          (realTaylor N B.reference z.re z.im).im|
          ≤ |(B.value z - realTaylor N B.reference z.re z.im).im| +
            |(realTaylor N B.reference z.re z.im).im| := abs_add_le _ _
      _ ≤ T.commonBound * |z.im| + (N : ℝ) * T.commonBound * |z.im| :=
        add_le_add (Complex.abs_im_le_norm _ |>.trans herr') htaylorImag
  have hvalue := T.background_value i sign j l hz
  calc
    |(((T.test i).geometry.determination sign j).background z l).im| = |(B.value z).im| := by
      exact congrArg (fun w : ℂ => |w.im|) hvalue.symm
    _ ≤ T.commonBound * |z.im| + (N : ℝ) * T.commonBound * |z.im| := himControl
    _ = (((X.plan array R').working.taylorOrder : ℝ) + 1) * T.commonBound * |z.im| := by
      dsimp [N]
      ring

private theorem MixedWeightedChart.planChartControlled_local
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i)) :
    2 + X.extraWeight ≤ (X.plan array R').working.minimumSideWeight ∧
      ∃ M : ℝ, ∃ pw : ℕ, ∃ εm : VanishingModulus, ∀ i,
        ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos)
          X.boxRoom M pw εm (T.test i) := by
  exact X.plan_chartControlled array R' T E'

private theorem weightedBandGrowth_cauchy_short_words {d : ℕ}
    {f : ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R M : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hana : AnalyticOnNhd ℂ f (Metric.ball x₀ R))
    (hbnd : ∀ x ∈ Metric.ball x₀ R, ‖f x‖ ≤ M) (N : ℕ) :
    ∀ v : List (ComplexDerivativeSlot d), v.length ≤ N →
      ‖complexIndependentJet v f x₀‖ ≤ max 1 M * (((N : ℝ) + 1) / R) ^ N := by
  intro v hv
  let M₁ := max 1 M
  let δ : ℝ := R / ((N : ℝ) + 1)
  let Q : ℝ := ((N : ℝ) + 1) / R
  have hM1 : 0 ≤ M₁ := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  have hMle : M ≤ M₁ := le_max_right _ _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    calc
      (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
      _ = ((N : ℝ) + 1) / 1 := by ring
      _ ≤ ((N : ℝ) + 1) / R :=
        div_le_div_of_nonneg_left (by positivity) hR hR1
  have hlen : (v.length : ℝ) ≤ N := by exact_mod_cast hv
  have hshare : (v.length : ℝ) * δ < R := by
    have hlenlt : (v.length : ℝ) < (N : ℝ) + 1 := by linarith
    have hfrac : (v.length : ℝ) / ((N : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).2 hlenlt
    calc
      (v.length : ℝ) * δ = R * ((v.length : ℝ) / ((N : ℝ) + 1)) := by
        dsimp [δ]
        field_simp
      _ < R * 1 := mul_lt_mul_of_pos_left hfrac hR
      _ = R := by ring
  have hcenter : x₀ ∈ Metric.ball x₀ (R - (v.length : ℝ) * δ) := by
    apply Metric.mem_ball.mpr
    rw [dist_self]
    exact sub_pos.mpr hshare
  have hjet := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    hana (fun x hx => (hbnd x hx).trans hMle) v hδ (y := x₀) hcenter
  have hinv : δ⁻¹ = Q := by
    dsimp [δ, Q]
    field_simp
  have hscale : M₁ / δ ^ v.length = M₁ * Q ^ v.length := by
    rw [div_eq_mul_inv, ← inv_pow, hinv]
  have hfirst : ‖complexIndependentJet v f x₀‖ ≤ M₁ * Q ^ v.length := by
    calc
      _ ≤ M₁ / δ ^ v.length := hjet
      _ = M₁ * Q ^ v.length := hscale
  have hpow : Q ^ v.length ≤ Q ^ N := pow_le_pow_right₀ hQ hv
  exact hfirst.trans (mul_le_mul_of_nonneg_left hpow hM1)

private theorem weightedBandGrowth_uniformJetProductBound
    (X : MixedWeightedChart word A) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : List (ComplexDerivativeSlot (n + k))), v.length ≤ N →
      ∀ (f g : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
        (U : Set (ComplexSpace (n + k))) (Mf Mg : ℝ),
        IsOpen U → x ∈ U →
        ContDiffOn ℝ (⊤ : ℕ∞) f U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
        (∀ q : List (ComplexDerivativeSlot (n + k)), q.length ≤ v.length →
          ‖complexIndependentJet q f x‖ ≤ Mf) →
        (∀ q : List (ComplexDerivativeSlot (n + k)), q.length ≤ v.length →
          ‖complexIndependentJet q g x‖ ≤ Mg) →
        ‖complexIndependentJet v (fun y => f y * g y) x‖ ≤ B * Mf * Mg := by
  classical
  let Vs := weightedBandGrowth_wordsOfLengthAtMost (d := n + k) N
  have hVs : Vs.Nonempty := by
    refine ⟨[], ?_⟩
    simp [Vs, weightedBandGrowth_wordsOfLengthAtMost]
  let Bof := fun v : List (ComplexDerivativeSlot (n + k)) =>
    Classical.choose (MixedWeightedChart.jet_mul_bound v)
  have hBof : ∀ v, 0 ≤ Bof v ∧ ∀ (f g : ComplexSpace (n + k) → ℂ)
      (x : ComplexSpace (n + k)) (U : Set (ComplexSpace (n + k))) (Mf Mg : ℝ),
      IsOpen U → x ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) f U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
      (∀ q : List (ComplexDerivativeSlot (n + k)), q.length ≤ v.length →
        ‖complexIndependentJet q f x‖ ≤ Mf) →
      (∀ q : List (ComplexDerivativeSlot (n + k)), q.length ≤ v.length →
        ‖complexIndependentJet q g x‖ ≤ Mg) →
      ‖complexIndependentJet v (fun y => f y * g y) x‖ ≤ Bof v * Mf * Mg := by
    intro v
    rcases Classical.choose_spec (MixedWeightedChart.jet_mul_bound v) with ⟨hB, hb⟩
    refine ⟨hB, ?_⟩
    intro f g x U Mf Mg hU hx hf hg hF hG
    have hMf : 0 ≤ Mf := by
      have h := hF [] (by simp)
      exact (norm_nonneg _).trans h
    have hMg : 0 ≤ Mg := by
      have h := hG [] (by simp)
      exact (norm_nonneg _).trans h
    exact hb f g x U Mf Mg hU hx hf hg hF hG
  let B := Vs.sup' hVs Bof
  have hnil : ([] : List (ComplexDerivativeSlot (n + k))) ∈ Vs := by
    simp [Vs, weightedBandGrowth_wordsOfLengthAtMost]
  have hB : 0 ≤ B := le_trans ((hBof ([] : List (ComplexDerivativeSlot (n + k)))).1)
    (Finset.le_sup' Bof hnil)
  refine ⟨B, hB, ?_⟩
  intro v hv f g x U Mf Mg hU hx hf hg hF hG
  have hvSet : v ∈ Vs := by simp [Vs, weightedBandGrowth_wordsOfLengthAtMost, hv]
  have hBv : Bof v ≤ B := Finset.le_sup' Bof hvSet
  have hMf : 0 ≤ Mf := (norm_nonneg _).trans (hF [] (by simp))
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hG [] (by simp))
  calc
    ‖complexIndependentJet v (fun y => f y * g y) x‖ ≤ Bof v * Mf * Mg :=
      (hBof v).2 f g x U Mf Mg hU hx hf hg hF hG
    _ = Bof v * (Mf * Mg) := by ring
    _ ≤ B * (Mf * Mg) := mul_le_mul_of_nonneg_right hBv (mul_nonneg hMf hMg)
    _ = B * Mf * Mg := by ring

private theorem weightedBandGrowth_eventuallyAnd
    {ι : Type} {R : PacketRequest m n k b} (T : ControlledPacketTests F b R ι)
    {P Q : ℝ → RateThreshold m → Prop}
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

private theorem weightedBandGrowth_eventuallyForallMem
    {ι : Type} {R : PacketRequest m n k b} (T : ControlledPacketTests F b R ι)
    {β : Type} (L : List β) (P : ∀ t, t ∈ L → ℝ → RateThreshold m → Prop)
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
      have htail : ∀ t' ht', EventuallyInThreshold T (P t' (List.mem_cons_of_mem t ht')) := by
        intro t' ht'
        exact h t' (List.mem_cons_of_mem t ht')
      have eTail := ih (fun t' ht' => P t' (List.mem_cons_of_mem t ht')) htail
      have eHead := h t List.mem_cons_self
      rcases weightedBandGrowth_eventuallyAnd T eHead eTail with ⟨K₀, H₀, hExpr, hBoth⟩
      refine ⟨K₀, H₀, hExpr, ?_⟩
      intro K H hK hKeep t' ht'
      have hb := hBoth K H hK hKeep
      rcases List.mem_cons.mp ht' with heq | hmem
      · subst t'
        exact hb.1
      · exact hb.2 t' hmem

private theorem weightedBandGrowth_labelComponents {m : ℕ}
    (l : Bool × PacketLabel m) {sign : Bool} {j : Fin m} {α : Space j.val}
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

private theorem weightedBandGrowth_geometryThreshold
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (hm : 0 < m) (T₀ : ℝ) :
    ∃ U : ℝ, ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        (∀ l, T₀ ≤ (T.test i).path.referenceLog l z.re) ∧
        (T.test i).geometry.error.value z.re ≤ 1 ∧
        ∀ l q : Fin m, l < q →
          (T.test i).path.referenceLog q z.re ≤ (T.test i).path.referenceLog l z.re := by
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m := ⟨
    ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
      [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0⟩
  refine ⟨U, H, ?_, ?_⟩
  · intro e he
    change e ∈ ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
      [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0 at he
    rcases List.mem_append.mp he with hleft | hgap
    · rcases List.mem_append.mp hleft with hlogs | hlast
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hlogs
        obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
        exact ⟨t, ht, hte.symm⟩
      · simp only [List.mem_singleton] at hlast
        subst e
        obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
        exact ⟨t, ht, hte.symm⟩
    · obtain ⟨l, q, hlq, rfl⟩ := mem_allGapComparisons.mp hgap
      obtain ⟨t, ht, hte⟩ := T.gap_comparisons l q hlq
      exact ⟨t, ht, hte.symm⟩
  · intro i sign j z hz hready
    have hlogs : ∀ l : Fin m, T₀ ≤ (T.test i).path.referenceLog l z.re := by
      intro l
      have h := hready (.logarithm l, T₀) (by
        change (.logarithm l, T₀) ∈
          ((List.finRange m).map (fun q => (.logarithm q, T₀)) ++
            [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0
        apply List.mem_append_left
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩)
      exact h
    have hlastEq : (T.test i).path.smallestNode = last := by
      apply Fin.ext
      have hlast := (T.test i).path.smallest_last
      simp only [last]
      omega
    have hreadyLast : Real.exp U ≤ (T.test i).path.referenceLog last z.re := by
      have h := hready (.logarithm last, Real.exp U) (by
        change (.logarithm last, Real.exp U) ∈
          ((List.finRange m).map (fun q => (.logarithm q, T₀)) ++
            [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0
        apply List.mem_append_left
        apply List.mem_append_right
        simp)
      exact h
    have hpathStart : (T.test i).path.start < z.re := by
      calc
        (T.test i).path.start ≤ (T.test i).geometry.commonStart :=
          (T.test i).geometry.path_start
        _ < z.re := by
          rw [← (T.test i).geometry.common_start sign j]
          exact hz.1
    have hzU : U ≤ z.re := by
      rw [← hlastEq, (T.test i).path.smallest_log z.re hpathStart, Real.exp_le_exp] at hreadyLast
      exact hreadyLast
    have herr : (T.test i).geometry.error.value z.re ≤ 1 := by
      exact (T.geometry_error_le_of_mem_room hz).trans (hU z.re hzU).le
    have hgaps : ∀ l q : Fin m, l < q →
        (T.test i).path.referenceLog q z.re ≤ (T.test i).path.referenceLog l z.re := by
      intro l q hlq
      have hmem : (gapExpression l q, 0) ∈
          ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
            [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0 := by
        change (gapExpression l q, 0) ∈
          ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
            [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0
        exact List.mem_append_right _ ((mem_allGapComparisons).2 ⟨l, q, hlq, rfl⟩)
      have h := hready (gapExpression l q, 0) hmem
      have hgapEq : (gapExpression l q).eval (T.test i).path z.re =
          (T.test i).path.referenceLog l z.re - (T.test i).path.referenceLog q z.re := by
        simp [gapExpression, RateExpression.eval]
        ring
      rw [hgapEq] at h
      change (0 : ℝ) ≤ (T.test i).path.referenceLog l z.re -
        (T.test i).path.referenceLog q z.re at h
      linarith
    exact ⟨hlogs, herr, hgaps⟩

private theorem weightedBandGrowth_chartComparison_mem
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {e : RateExpression m × ℝ}
    (he : ChartComparison e) :
    ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  rcases he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
  · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, hj.trans hte.symm⟩
  · obtain ⟨t, ht, hte⟩ := T.gap_comparisons i j hij
    exact ⟨t, ht, hj.trans hte.symm⟩

private def weightedBandGrowth_LabelProperty
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (l : Bool × PacketLabel m) (hl : l ∈ requestedMainLabels (X.plan array R').working)
    (K : ℝ) (H : RateThreshold m) : Prop :=
  ∀ i sign (j : Fin m) (α : Space j.val),
    l = (sign, ⟨j.castSucc, α⟩) → X.LabelWeighted array sign j α →
    ∀ v ∈ (X.plan array R').working.derivatives, ∀ z,
      z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
      logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet v z) ≤
        K * (((T.test i).geometry.determination sign j).scale j z).re +
          K * (T.test i).path.enteringExceptional j

private theorem weightedBandGrowth_enteringExceptional_nonneg
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  classical
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · let q : Fin m := ⟨j.val - 1, by omega⟩
    unfold FreePath.exceptional
    cases hq : P.uncappedAnchor q with
    | none => simp [hq]
    | some x =>
        have hx := P.uncapped_positive q x hq
        simp [hq]
        apply Real.log_nonneg
        linarith
  · exact le_rfl

private theorem weightedBandGrowth_weightedValueJetNorm
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : Fin m) (α : Space j.val) (p : ℤ)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hBinU : U ⊆ X.binAnnulus p)
    (hExtractAna : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      AnalyticOnNhd ℂ ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U)
    (x : ComplexSpace (n + k)) (hx : x ∈ U) (N : ℕ) (Cw Mg : ℝ)
    (hCw : 0 ≤ Cw) (hMg : 0 ≤ Mg)
    (hweight : ∀ q : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v (fun y => (X.weight q y : ℂ)) x‖ ≤ Cw)
    (hextract : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
        ‖complexIndependentJet v ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) x‖ ≤ Mg) :
    ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v (X.weightedValue ν hν stage j.val j.isLt.le α) x‖ ≤
        3 * (Classical.choose (weightedBandGrowth_uniformJetProductBound X N)) * Cw * Mg := by
  classical
  let B := Classical.choose (weightedBandGrowth_uniformJetProductBound X N)
  have hB : 0 ≤ B := (Classical.choose_spec (weightedBandGrowth_uniformJetProductBound X N)).1
  let Sbin : Finset ℤ := {p - 1, p, p + 1}
  let f : ℤ → ComplexSpace (n + k) → ℂ := fun q y =>
    (X.weight q y : ℂ) * (X.rawPres ν hν stage q).extract j.val j.isLt.le α y
  have hsumEq : EqOn (X.weightedValue ν hν stage j.val j.isLt.le α)
      (fun y => ∑ q ∈ Sbin, f q y) U := by
    intro y hy
    exact X.weightedValue_eq_sum ν hν stage j.val j.isLt.le α p (hBinU hy)
  have hWeightSmooth : ∀ q, q ∈ Sbin →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (X.weight q y : ℂ)) U := by
    intro q hq
    exact (weightedBandGrowth_contDiffWeightOnBinAnnulus X q p).mono hBinU
  have hExtractSmooth : ∀ q, q ∈ Sbin →
      ContDiffOn ℝ (⊤ : ℕ∞)
        ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U := by
    intro q hq
    have he : AnalyticOnNhd ℂ ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U :=
      hExtractAna q (by simpa [Sbin] using hq)
    exact (he.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have htermSmooth : ∀ q, q ∈ Sbin → ContDiffOn ℝ (⊤ : ℕ∞) (f q) U := by
    intro q hq
    exact (hWeightSmooth q hq).mul (hExtractSmooth q hq)
  have hsumSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ q ∈ Sbin, f q y) U := by
    apply ContDiffOn.sum
    intro q hq
    exact (htermSmooth q (by simpa [Sbin] using hq))
  have hcard : Sbin.card ≤ 3 := by
    have h1 : p - 1 ≠ p := by omega
    have h2 : p - 1 ≠ p + 1 := by omega
    have h3 : p ≠ p + 1 := by omega
    simp [Sbin, h1, h2, h3]
  have hcardR : (Sbin.card : ℝ) ≤ 3 := by exact_mod_cast hcard
  intro v hv
  have hjetEq := weightedBandGrowth_jet_eqOn_open hU hsumEq v x hx
  have hjetSum := weightedBandGrowth_jet_finsum Sbin f U hU htermSmooth v x hx
  have hnormSum :
      ‖complexIndependentJet v (fun y => ∑ q ∈ Sbin, f q y) x‖ ≤
        ∑ q ∈ Sbin, ‖complexIndependentJet v (f q) x‖ := by
    rw [hjetSum]
    exact norm_sum_le _ _
  calc
    ‖complexIndependentJet v (X.weightedValue ν hν stage j.val j.isLt.le α) x‖ =
        ‖complexIndependentJet v (fun y => ∑ q ∈ Sbin, f q y) x‖ := by rw [hjetEq]
    _ ≤ ∑ q ∈ Sbin, ‖complexIndependentJet v (f q) x‖ := hnormSum
    _ ≤ ∑ q ∈ Sbin, B * Cw * Mg := by
      apply Finset.sum_le_sum
      intro q hq
      have hsmoothW : ∀ u : List (ComplexDerivativeSlot (n + k)),
          u.length ≤ v.length → ‖complexIndependentJet u (fun y => (X.weight q y : ℂ)) x‖ ≤ Cw :=
        fun u hu => hweight q u (hu.trans hv)
      have hsmoothE : ∀ u : List (ComplexDerivativeSlot (n + k)),
          u.length ≤ v.length →
            ‖complexIndependentJet u ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) x‖ ≤ Mg :=
        fun u hu => hextract q (by simpa [Sbin] using hq) u (hu.trans hv)
      have hExtAna : AnalyticOnNhd ℂ
          ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U :=
        hExtractAna q (by simpa [Sbin] using hq)
      have hExtSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
          ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U :=
        (hExtAna.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
      have hmul := (Classical.choose_spec (weightedBandGrowth_uniformJetProductBound X N)).2
        v hv (fun y => (X.weight q y : ℂ))
        ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) x U Cw Mg
        hU hx (hWeightSmooth q (by simpa [Sbin] using hq))
        hExtSmooth hsmoothW hsmoothE
      exact hmul
    _ ≤ 3 * B * Cw * Mg := by
      calc
        _ = (Sbin.card : ℝ) * (B * Cw * Mg) := by simp [Finset.sum_const]
        _ = (B * (Cw * Mg)) * (Sbin.card : ℝ) := by ring
        _ ≤ (B * (Cw * Mg)) * 3 :=
          mul_le_mul_of_nonneg_left hcardR (mul_nonneg hB (mul_nonneg hCw hMg))
        _ = 3 * B * Cw * Mg := by ring

private theorem weightedBandGrowth_weightedValueCauchyBound
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : Fin m) (α : Space j.val) (p : ℤ) (x₀ : ComplexSpace (n + k)) (N : ℕ)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hx₀U : x₀ ∈ U) (hUball : U ⊆ Metric.ball x₀ r)
    (hBinU : U ⊆ X.binAnnulus p)
    (hExtractAnaBall : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      AnalyticOnNhd ℂ ((X.rawPres ν hν stage q).extract j.val j.isLt.le α)
        (Metric.ball x₀ r))
    (Mext : ℝ)
    (hExtractBoundBall : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ x ∈ Metric.ball x₀ r,
        ‖(X.rawPres ν hν stage q).extract j.val j.isLt.le α x‖ ≤ Mext)
    (hMext : 0 ≤ Mext)
    (g : ComplexSpace (n + k) → ℂ)
    (hga : AnalyticOnNhd ℂ g (Metric.ball x₀ r))
    (hmod : ∀ x ∈ Metric.ball x₀ r,
      binModulus X.extension X.binNode x = Real.exp (g x).re)
    (hosc : ∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ Real.log 2) :
    ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v (X.weightedValue ν hν stage j.val j.isLt.le α) x₀‖ ≤
        3 * (Classical.choose (weightedBandGrowth_uniformJetProductBound X N)) *
          ((Classical.choose (weightedBandGrowth_uniformWeightJetBound X N)) / r ^ N) *
          (max 1 Mext * (((N : ℝ) + 1) / r) ^ N) := by
  let Cw := Classical.choose (weightedBandGrowth_uniformWeightJetBound X N)
  have hCw : 0 ≤ Cw := (Classical.choose_spec (weightedBandGrowth_uniformWeightJetBound X N)).1
  have hweight := (Classical.choose_spec (weightedBandGrowth_uniformWeightJetBound X N)).2
  let Mg : ℝ := max 1 Mext * (((N : ℝ) + 1) / r) ^ N
  have hMg : 0 ≤ Mg := by dsimp [Mg]; positivity
  have hweight' : ∀ q : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
      ‖complexIndependentJet v (fun y => (X.weight q y : ℂ)) x₀‖ ≤ Cw / r ^ N := by
    intro q v hv
    have hlog2le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    exact hweight v hv q x₀ r g hr hr1 hga hmod
      (fun x hx => (hosc x hx).trans hlog2le)
  have hExtractJet : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
        ‖complexIndependentJet v ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) x₀‖ ≤ Mg := by
    intro q hq v hv
    have hana := hExtractAnaBall q hq
    have hbnd : ∀ x ∈ Metric.ball x₀ r,
        ‖(X.rawPres ν hν stage q).extract j.val j.isLt.le α x‖ ≤ Mext :=
      hExtractBoundBall q hq
    have hC := weightedBandGrowth_cauchy_short_words hr hr1 hana hbnd N v hv
    dsimp [Mg]
    exact hC
  
  intro v hv
  have hExtractAnaU : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      AnalyticOnNhd ℂ ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U := by
    intro q hq
    exact (hExtractAnaBall q hq).mono hUball
  have hnorm := weightedBandGrowth_weightedValueJetNorm X ν hν stage j α p
    U hU hBinU hExtractAnaU x₀ hx₀U N
    (Cw / r ^ N) Mg (div_nonneg hCw (pow_nonneg hr.le _)) hMg hweight' hExtractJet
  simpa [Mg, Cw] using hnorm v hv

private theorem weightedBandGrowth_scaleGeometry
    (X : MixedWeightedChart word A) (array : PairedArray m n b) {R : PacketRequest m n k b}
    {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).belowSide)
    (hErr : (T.test i).geometry.error.value z.re ≤ 1)
    (hGap : ∀ l : Fin m, j ≤ l →
      (T.test i).path.referenceLog l z.re ≤ (T.test i).path.referenceLog j z.re) :
    ∃ L W s : ℝ,
      0 ≤ L ∧ L = (T.test i).path.referenceLog j z.re ∧
      1 ≤ W ∧ W = Real.exp (L + 1) ∧
      0 ≤ s ∧ s = (((T.test i).geometry.determination sign j).scale j z).re ∧
      (∀ l, flagScales X.baseExtension ((T.test i).input z) l =
        ((T.test i).geometry.determination sign j).scale l z) ∧
      (∀ l, j ≤ l → ‖flagScales X.baseExtension ((T.test i).input z) l‖ ≤ W) ∧
      (∀ l, j ≤ l → |(flagScales X.baseExtension ((T.test i).input z) l).re| ≤ s) ∧
      Real.exp L / (T.commonBound * Real.rpow L
        ((T.test i).geometry.sidePower + 1)) ≤ s := by
  let T' := T.test i
  let L : ℝ := T'.path.referenceLog j z.re
  let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
  let W : ℝ := Real.exp (L + 1)
  have hzRoom : z ∈ (T'.geometry.room sign j).domain := hz.1
  have hbg : ∀ l, (T'.geometry.determination sign j).background z l =
      X.extension.background (T'.ordinary.value z) l :=
    Hilbert16.OneRateLayers.chartBackground_of_evaluation
      (X.jet array) X.nodes_pos (E' i) sign j z hzRoom
  have hscaleExt : ∀ l, flagScales X.extension (T'.input z) l =
      (T'.geometry.determination sign j).scale l z := by
    intro l
    exact Hilbert16.OneRateLayers.flagScales_input_eq_scale X.extension T' hzRoom (hbg) l
  have hscaleEq : ∀ l, flagScales X.baseExtension (T'.input z) l =
      (T'.geometry.determination sign j).scale l z := by
    intro l
    simpa [MixedWeightedChart.extension, FlagChartExtension.restrict, flagScales] using
      hscaleExt l
  have hLpos : 0 < L := by
    dsimp [L]
    exact lt_trans zero_lt_one
      (T'.geometry.reference_positive sign j j z.re hzRoom.1)
  have hScalePos : 0 < s := by
    dsimp [s]
    have hret := T'.geometry.retained_buffer sign j j z le_rfl hzRoom
    have hnum : 0 < T'.path.scale j z.re := by
      rw [FreePath.scale]
      exact Real.exp_pos _
    have hden : 0 < (1 + T'.path.referenceLog j z.re) ^ T'.geometry.bufferPower :=
      pow_pos (by linarith [T'.geometry.reference_positive sign j j z.re hzRoom.1]) _
    exact lt_of_lt_of_le (div_pos hnum hden) hret
  have hsumNonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
      ((T'.geometry.determination sign j).scale l z).re := by
    apply Finset.sum_nonneg
    intro l hl
    have hjl : j < l := (Finset.mem_filter.mp hl).2
    have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl) hzRoom
    have hnum : 0 < T'.path.scale l z.re := by rw [FreePath.scale]; exact Real.exp_pos _
    have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
      pow_pos (by linarith [T'.geometry.reference_positive sign j l z.re hzRoom.1]) _
    exact (lt_of_lt_of_le (div_pos hnum hden) hret).le
  have hsumPoint : ∀ l : Fin m, j < l →
      ((T'.geometry.determination sign j).scale l z).re ≤
        ∑ q ∈ Finset.univ.filter (j < ·),
          ((T'.geometry.determination sign j).scale q z).re := by
    intro l hjl
    have hterm : ∀ q ∈ Finset.univ.filter (j < ·),
        0 ≤ ((T'.geometry.determination sign j).scale q z).re := by
      intro q hq
      have hqj : j < q := (Finset.mem_filter.mp hq).2
      have hret := T'.geometry.retained_buffer sign j q z (le_of_lt hqj) hzRoom
      have hnum : 0 < T'.path.scale q z.re := by rw [FreePath.scale]; exact Real.exp_pos _
      have hden : 0 < (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower :=
        pow_pos (by linarith [T'.geometry.reference_positive sign j q z.re hzRoom.1]) _
      exact (lt_of_lt_of_le (div_pos hnum hden) hret).le
    exact Finset.single_le_sum hterm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩)
  have hside := T'.geometry.inward_buffer sign j z hzRoom hz.2
  have hside' := hside
  rw [FreePath.scale] at hside'
  have hsumSide : T'.geometry.sideWeight *
      ∑ l ∈ Finset.univ.filter (j < ·),
        ((T'.geometry.determination sign j).scale l z).re ≤ s := by
    have hfloor : 0 < Real.exp L /
        (T'.geometry.constant * Real.rpow L (T'.geometry.sidePower + 1)) := by
      exact div_pos (Real.exp_pos _) (mul_pos T'.geometry.constant_positive
        (Real.rpow_pos_of_pos hLpos _))
    dsimp [s, L]
    linarith [hside']
  have hrealAbs : ∀ l : Fin m, j ≤ l →
      |((T'.geometry.determination sign j).scale l z).re| ≤ s := by
    intro l hjl
    by_cases heq : l = j
    · subst l
      dsimp [s]
      rw [abs_of_nonneg hScalePos.le]
    · have hlt : j < l := lt_of_le_of_ne hjl (Ne.symm heq)
      have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hlt) hzRoom
      have hnum : 0 < T'.path.scale l z.re := by rw [FreePath.scale]; exact Real.exp_pos _
      have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
        pow_pos (by linarith [T'.geometry.reference_positive sign j l z.re hzRoom.1]) _
      have hpos : 0 < ((T'.geometry.determination sign j).scale l z).re :=
        lt_of_lt_of_le (div_pos hnum hden) hret
      have hsingle := hsumPoint l hlt
      have hsumBound :
          ∑ q ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale q z).re ≤ s := by
        have hsw : 2 ≤ T'.geometry.sideWeight := T'.geometry.sideWeight_large
        have hsumnn := hsumNonneg
        nlinarith [hsumSide]
      have hle : ((T'.geometry.determination sign j).scale l z).re ≤ s :=
        hsingle.trans hsumBound
      rw [abs_of_nonneg hpos.le]
      exact hle
  have hbuffer : Real.exp L / (T.commonBound * Real.rpow L
      (T'.geometry.sidePower + 1)) ≤ s := by
    have hgeoDen : 0 < T'.geometry.constant *
        Real.rpow L (T'.geometry.sidePower + 1) :=
      mul_pos T'.geometry.constant_positive (Real.rpow_pos_of_pos hLpos _)
    have hdenLe : T'.geometry.constant * Real.rpow L
        (T'.geometry.sidePower + 1) ≤
        T.commonBound * Real.rpow L (T'.geometry.sidePower + 1) :=
      mul_le_mul_of_nonneg_right (T.geometry_bound i)
        (Real.rpow_nonneg hLpos.le (T'.geometry.sidePower + 1))
    have hfrac : Real.exp L / (T.commonBound * Real.rpow L
          (T'.geometry.sidePower + 1)) ≤
        Real.exp L / (T'.geometry.constant * Real.rpow L (T'.geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hgeoDen hdenLe
    have hleft : 0 ≤ T'.geometry.sideWeight *
        ∑ l ∈ Finset.univ.filter (j < ·),
          ((T'.geometry.determination sign j).scale l z).re :=
      mul_nonneg T'.geometry.sideWeight_positive.le hsumNonneg
    have hinward := T'.geometry.inward_buffer sign j z hzRoom hz.2
    rw [FreePath.scale] at hinward
    exact hfrac.trans (le_trans
      (le_add_of_nonneg_left hleft) hinward)
  refine ⟨L, W, s, hLpos.le, rfl, ?_, rfl, hScalePos.le, rfl, hscaleEq, ?_, ?_, hbuffer⟩
  · dsimp [W, L]
    simpa using (Real.exp_le_exp.mpr
      (by linarith : (0 : ℝ) ≤ T'.path.referenceLog j z.re + 1))
  · intro l hjl
    rw [hscaleEq l, BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hangular := T'.geometry.angular_real sign j l z hjl hzRoom
    have hlogupper : ((T'.geometry.determination sign j).logarithm l z).re ≤
        T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
      have := (abs_le.mp hangular).2
      linarith
    calc
      ((T'.geometry.determination sign j).logarithm l z).re ≤
          T'.path.referenceLog l z.re + T'.geometry.error.value z.re := hlogupper
      _ ≤ T'.path.referenceLog j z.re + 1 := by
        have hGap' : T'.path.referenceLog l z.re ≤ L := by simpa [T'] using hGap l hjl
        dsimp [L] at hGap'
        linarith [hErr]
      _ = L + 1 := rfl
  · intro l hjl
    rw [hscaleEq l]
    exact hrealAbs l hjl

private def weightedBandGrowth_PolePremise
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (x₀ : ComplexSpace (n + k)) (delta : ℝ) : Prop :=
  (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt j.val x₀) ∧
  poleRatioSector (X.poleInverseRadius ν hν)
    ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val x₀)) ∧
  (X.poleLattices ν hν j.val).Separated
    ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val x₀)) delta

private structure WeightedBandExtractionBounds
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : Fin m) (α : Space j.val) where
  C₀ : ℝ
  ε₀ : ℝ
  M : ℝ
  c : ℝ
  N : ℕ
  C₀_ge_one : 1 ≤ C₀
  ε₀_pos : 0 < ε₀
  M_nonneg : 0 ≤ M
  c_nonneg : 0 ≤ c
  estimate : ∀ (p : ℤ) (W s delta : ℝ), 1 ≤ W → 0 ≤ s → 0 < delta → delta ≤ 1 →
    ∀ x₀ ∈ (X.rawPres ν hν stage p).extractDomain j.val,
      binModulus X.extension X.binNode x₀ ∈ binRange p →
      (∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
      (∀ l, j ≤ l → |(flagScales X.baseExtension x₀ l).re| ≤ s) →
      (stage = false → weightedBandGrowth_PolePremise X ν hν j x₀ delta) →
      AnalyticOnNhd ℂ ((X.rawPres ν hν stage p).extract j.val j.isLt.le α)
        (Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta)) ∧
      ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta),
        ‖(X.rawPres ν hν stage p).extract j.val j.isLt.le α x‖ ≤
          M * W ^ N * delta⁻¹ ^ N * Real.exp (c * s)

private theorem weightedBandGrowth_restrict_extract_eq
    {E : FlagChartExtension D} (P : FlagPresentation E) (ρ : ℝ) (hρ : 0 < ρ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) :
    (P.restrictBall ρ hρ).extract j hj α = P.extract j hj α := by
  funext x
  have hpoint : ∀ x, (P.restrictBall ρ hρ).pointAt j x = P.pointAt j x := by
    intro y
    rfl
  have hshift : ∀ t x, (P.restrictBall ρ hρ).shifted j t x = P.shifted j t x := by
    intro t y
    rfl
  have hmatch : ∀ β, (P.restrictBall ρ hρ).Matches j hj α β = P.Matches j hj α β := by
    intro β
    rfl
  have hvalue : (P.restrictBall ρ hρ).value = P.value := rfl
  unfold FlagPresentation.extract
  apply finsum_congr
  intro β
  rw [hmatch β, hvalue, hpoint x]
  simp only [hshift]
  rfl

private theorem weightedBandGrowth_raw_extract_eq
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (p : ℤ) (j : Fin m) (α : Space j.val) :
    (X.rawPres ν hν stage p).extract j.val j.isLt.le α =
      (X.pres ν hν stage p).extract j.val j.isLt.le α := by
  exact weightedBandGrowth_restrict_extract_eq (X.pres ν hν stage p)
    X.radius X.radius_pos j.val j.isLt.le α

private theorem weightedBandGrowth_extractionBounds
    (X : MixedWeightedChart word A)
    (j : Fin m) (α : Space j.val) (hν : 0 ≤ X.charge α) (hlead : X.lead < j)
    (hbin : j.val < X.binLimit) :
    Nonempty (WeightedBandExtractionBounds X (X.charge α) hν
      (bandStage X.binNode j.val) j α) := by
  by_cases hmerom : j ≤ X.binNode
  · obtain ⟨C₀, ε₀, M, c, N, hC₀, hε₀, hM, hc, hball⟩ :=
      X.prefix_pole_ball j α hlead hmerom hν
    have hstage : bandStage X.binNode j.val = false := by
      simp [bandStage]
      omega
    rw [hstage]
    refine ⟨{
      C₀ := C₀
      ε₀ := ε₀
      M := M
      c := c
      N := N
      C₀_ge_one := hC₀
      ε₀_pos := hε₀
      M_nonneg := hM
      c_nonneg := hc
      estimate := ?_ }⟩
    intro p W s delta hW hs hδ hδ1 x₀ hx₀ hbinrange hscales hreal hPole
    obtain ⟨hreg, hsec, hsep⟩ := hPole rfl
    have hExtractEq : (X.rawPres (X.charge α) hν false p).extract j.val j.isLt.le α =
        ((X.basePres (X.charge α) hν).withRoomValue
          (X.room (X.charge α) hν false p) (X.room_open (X.charge α) hν false p)
          (X.value (X.charge α) hν false p) (X.value_analytic (X.charge α) hν false p)).extract
          j.val j.isLt.le α := by
      simpa [MixedWeightedChart.pres, MixedWeightedChart.charge] using
        (weightedBandGrowth_raw_extract_eq X (X.charge α) hν false p j α)
    have hball' := hball p W s delta hW hs hδ hδ1 x₀ hx₀ hbinrange hscales hreal hreg hsec hsep
    refine ⟨?_, ?_⟩
    · rw [hExtractEq]
      exact hball'.1
    · intro x hx
      rw [hExtractEq]
      exact hball'.2 x hx
  · have hafter : X.binNode.val < j.val := Fin.not_le.mp hmerom
    obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ :=
      X.prefix_ball j α hafter hbin hν
    have hstage : bandStage X.binNode j.val = true := by
      simp [bandStage]
      omega
    refine ⟨{
      C₀ := C₀
      ε₀ := ε₀
      M := M
      c := c
      N := 0
      C₀_ge_one := hC₀
      ε₀_pos := hε₀
      M_nonneg := hM
      c_nonneg := hc
      estimate := ?_ }⟩
    intro p W s delta hW hs hδ hδ1 x₀ hx₀ hbinrange hscales hreal hPole
    have hregular := hball p W s hW hs x₀ hx₀ hbinrange hscales hreal
    have hExtractEq :
        (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) p).extract j.val j.isLt.le α =
        ((X.basePres (X.charge α) hν).withRoomValue
          (X.room (X.charge α) hν (bandStage X.binNode j.val) p)
          (X.room_open (X.charge α) hν (bandStage X.binNode j.val) p)
          (X.value (X.charge α) hν (bandStage X.binNode j.val) p)
          (X.value_analytic (X.charge α) hν (bandStage X.binNode j.val) p)).extract
          j.val j.isLt.le α := by
      simpa [MixedWeightedChart.pres, MixedWeightedChart.charge] using
        (weightedBandGrowth_raw_extract_eq X (X.charge α) hν
          (bandStage X.binNode j.val) p j α)
    have hradius : poleCauchyRadius m 0 C₀ ε₀ c W s delta =
        ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1) := by
      simp [poleCauchyRadius]
    refine ⟨?_, ?_⟩
    · rw [hExtractEq, hradius]
      exact hregular.1
    · intro x hx
      have hx' : x ∈ Metric.ball x₀
          (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)) := by
        simpa [hradius] using hx
      rw [hExtractEq]
      simpa [MixedWeightedChart.charge] using hregular.2 x hx'

private theorem weightedBandGrowth_smallRadius
    (N : ℕ) (C₀ ε₀ c W s delta Cpt εw : ℝ)
    (hC₀ : 1 ≤ C₀) (hε₀ : 0 < ε₀) (hc : 0 ≤ c)
    (hW : 1 ≤ W) (hs : 0 ≤ s) (hδ : 0 < delta) (hδ1 : delta ≤ 1)
    (hCpt : 1 ≤ Cpt) (hεw : 0 < εw) :
    let ρ₀ : ℝ := min 1 (min ε₀ εw) / 2
    let r : ℝ := ρ₀ * delta ^ N * Real.exp (-(c * s)) /
      (C₀ * Cpt * W) ^ (m + 1 + N)
    0 < r ∧ r ≤ 1 ∧
      r ≤ poleCauchyRadius m N C₀ ε₀ c W s delta ∧
      r ≤ εw / (Cpt * W) ^ (m + 1) := by
  dsimp
  let ρ₀ : ℝ := min 1 (min ε₀ εw) / 2
  let r : ℝ := ρ₀ * delta ^ N * Real.exp (-(c * s)) /
    (C₀ * Cpt * W) ^ (m + 1 + N)
  have hρpos : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hρ1 : ρ₀ ≤ 1 := by
    dsimp [ρ₀]
    have hmin : min 1 (min ε₀ εw) ≤ 1 := min_le_left _ _
    nlinarith
  have hρε₀ : ρ₀ ≤ ε₀ := by
    dsimp [ρ₀]
    have hmin : min 1 (min ε₀ εw) ≤ min ε₀ εw := min_le_right _ _
    have hmin' : min ε₀ εw ≤ ε₀ := min_le_left _ _
    have hinner : 0 ≤ min ε₀ εw := le_min hε₀.le hεw.le
    have hnonneg : 0 ≤ min 1 (min ε₀ εw) := le_min (by norm_num) hinner
    nlinarith
  have hρεw : ρ₀ ≤ εw := by
    dsimp [ρ₀]
    have hmin : min 1 (min ε₀ εw) ≤ min ε₀ εw := min_le_right _ _
    have hmin' : min ε₀ εw ≤ εw := min_le_right _ _
    have hinner : 0 ≤ min ε₀ εw := le_min hε₀.le hεw.le
    have hnonneg : 0 ≤ min 1 (min ε₀ εw) := le_min (by norm_num) hinner
    nlinarith
  have hpowδ : delta ^ N ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hexp : Real.exp (-(c * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have h := mul_nonneg hc hs; nlinarith)
  have hnum0 : 0 ≤ ρ₀ * delta ^ N * Real.exp (-(c * s)) := by positivity
  have hnum1 : ρ₀ * delta ^ N * Real.exp (-(c * s)) ≤ 1 := by
    have hfirst : ρ₀ * delta ^ N ≤ 1 := by nlinarith [hρ1, hpowδ]
    exact (mul_le_of_le_one_right (by positivity) hexp).trans hfirst
  have hbase : 1 ≤ C₀ * Cpt * W := by
    calc
      (1 : ℝ) ≤ C₀ := hC₀
      _ ≤ C₀ * Cpt := le_mul_of_one_le_right (by positivity) hCpt
      _ ≤ C₀ * Cpt * W := le_mul_of_one_le_right (by positivity) hW
  have hden : 0 < (C₀ * Cpt * W) ^ (m + 1 + N) := pow_pos (by positivity) _
  have hden1 : 1 ≤ (C₀ * Cpt * W) ^ (m + 1 + N) := one_le_pow₀ hbase
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one hden).2 (hnum1.trans hden1)
  have hdenPrefix : (C₀ * W) ^ (m + 1 + N) ≤
      (C₀ * Cpt * W) ^ (m + 1 + N) :=
    pow_le_pow_left₀ (by positivity)
      (calc
        C₀ * W ≤ Cpt * (C₀ * W) := le_mul_of_one_le_left (by positivity) hCpt
        _ = C₀ * Cpt * W := by ring) _
  have hnumPrefix : ρ₀ * delta ^ N * Real.exp (-(c * s)) ≤
      ε₀ * delta ^ N * Real.exp (-(c * s)) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρε₀ (by positivity)) (by positivity)
  have hrPrefix : r ≤
      ε₀ * delta ^ N * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1 + N) := by
    dsimp [r]
    exact (div_le_div_of_nonneg_right hnumPrefix (pow_nonneg (by positivity) _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenPrefix)
  have hdenWeight : (Cpt * W) ^ (m + 1) ≤
      (C₀ * Cpt * W) ^ (m + 1 + N) := by
    calc
      (Cpt * W) ^ (m + 1) ≤ (C₀ * Cpt * W) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity)
          (calc
            Cpt * W ≤ C₀ * (Cpt * W) := le_mul_of_one_le_left (by positivity) hC₀
            _ = C₀ * Cpt * W := by ring) _
      _ ≤ (C₀ * Cpt * W) ^ (m + 1 + N) := by
        exact pow_le_pow_right₀ hbase (Nat.le_add_right _ _)
  have hnumWeight : ρ₀ * delta ^ N * Real.exp (-(c * s)) ≤ εw := by
    have hfactor : delta ^ N * Real.exp (-(c * s)) ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) hexp).trans hpowδ
    calc
      ρ₀ * delta ^ N * Real.exp (-(c * s)) = ρ₀ * (delta ^ N * Real.exp (-(c * s))) := by ring
      _ ≤ ρ₀ := mul_le_of_le_one_right hρpos.le hfactor
      _ ≤ εw := hρεw
  have hrWeight : r ≤ εw / (Cpt * W) ^ (m + 1) := by
    dsimp [r]
    exact (div_le_div_of_nonneg_right hnumWeight (pow_nonneg (by positivity) _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenWeight)
  exact ⟨hrpos, hr1, by simpa [poleCauchyRadius] using hrPrefix, hrWeight⟩

private theorem weightedBandGrowth_logPlusNorm_le_of_norm_le_exp
    {z : ℂ} {A : ℝ} (hA : 0 ≤ A) (hz : ‖z‖ ≤ Real.exp A) :
    logPlusNorm z ≤ A := by
  have hmax : max 1 ‖z‖ ≤ Real.exp A := by
    apply max_le
    · simpa using (Real.exp_le_exp.mpr hA)
    · exact hz
  unfold logPlusNorm
  exact (Real.log_le_log (by positivity) hmax).trans_eq (by rw [Real.log_exp])

private theorem weightedBandGrowth_logInv_smallRadius
    {L c s ρ delta C₀ Cpt W : ℝ} {Q D : ℕ} {r : ℝ}
    (hL : 0 ≤ L) (hc : 0 ≤ c) (hs : 0 ≤ s) (hρ : 0 < ρ)
    (hδ : 0 < delta) (hC₀ : 0 < C₀) (hCpt : 0 < Cpt) (hW : 0 < W)
    (hWeq : W = Real.exp (L + 1))
    (hr : r = ρ * delta ^ Q * Real.exp (-(c * s)) / (C₀ * Cpt * W) ^ D) :
    Real.log r⁻¹ = -Real.log ρ + (Q : ℝ) * Real.log delta⁻¹ + c * s +
      (D : ℝ) * (Real.log C₀ + Real.log Cpt + L + 1) := by
  rw [hr, Real.log_inv]
  rw [Real.log_div (by positivity) (by positivity)]
  rw [Real.log_pow]
  rw [show C₀ * Cpt * W = C₀ * (Cpt * W) by ring]
  rw [Real.log_mul hC₀.ne' (mul_ne_zero hCpt.ne' hW.ne')]
  rw [Real.log_mul hCpt.ne' hW.ne', hWeq, Real.log_exp]
  rw [show ρ * delta ^ Q * Real.exp (-(c * s)) =
    ρ * (delta ^ Q * Real.exp (-(c * s))) by ring]
  rw [Real.log_mul hρ.ne' (by positivity)]
  rw [Real.log_mul (pow_ne_zero Q hδ.ne') (Real.exp_pos (-(c * s))).ne']
  rw [Real.log_pow, Real.log_exp]
  rw [Real.log_inv]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
private theorem weightedBandGrowth_activeLabel_eventually_of_margin
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (l : Bool × PacketLabel m) (hl : l ∈ requestedMainLabels (X.plan array R').working)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlabel : l = (sign, ⟨j.castSucc, α⟩))
    (hactive : X.LabelWeighted array sign j α) (hν : 0 ≤ X.charge α)
    (hlead : X.lead < j) (hbin : j.val < X.binLimit)
    (Ka : ℝ) (hKa : 0 ≤ Ka) (Hmargin : RateThreshold m)
    (hMarginComp : ∀ e ∈ Hmargin.comparisons,
      ∃ t ∈ T.threshold.comparisons, e.1 = t.1)
    (hMargin : ∀ i z, z ∈ ((T.test i).geometry.room sign j).domain →
      z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ →
      Hmargin.Ready (T.test i).path z.re →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
        (bandStage X.binNode j.val = false →
          weightedBandGrowth_PolePremise X (X.charge α) hν j ((T.test i).input z) delta) ∧
        Real.log delta⁻¹ ≤ Ka * (((T.test i).geometry.determination sign j).scale j z).re +
          Ka * (T.test i).path.enteringExceptional j) :
    EventuallyInThreshold T (fun K H =>
      weightedBandGrowth_LabelProperty X array R' T E' l hl K H) := by
  classical
  let Rw := (X.plan array R').working
  let J : ℕ := Rw.derivatives.sup List.length
  let EB := Classical.choice (weightedBandGrowth_extractionBounds X j α hν hlead hbin)
  let B := Classical.choose (weightedBandGrowth_uniformJetProductBound X J)
  let Cw := Classical.choose (weightedBandGrowth_uniformWeightJetBound X J)
  have hB : 0 ≤ B := (Classical.choose_spec (weightedBandGrowth_uniformJetProductBound X J)).1
  have hCw : 0 ≤ Cw := (Classical.choose_spec (weightedBandGrowth_uniformWeightJetBound X J)).1
  obtain ⟨Cweight, εweight, hCweight, hεweight, hεweight1, hweightOsc⟩ :=
    weightedBandGrowth_weightLog_oscillation X j hbin
  obtain ⟨Cmotion, hCmotion, hmotion⟩ := X.point_motion
  let Cpt : ℝ := max Cweight Cmotion
  have hCpt : 1 ≤ Cpt := le_trans hCweight (le_max_left _ _)
  let ρ₀ : ℝ := min 1 (min EB.ε₀ εweight) / 2
  have hρpos : 0 < ρ₀ := by
    dsimp [ρ₀]
    exact div_pos (lt_min one_pos (lt_min EB.ε₀_pos hεweight)) (by norm_num)
  have hρ1 : ρ₀ ≤ 1 := by
    dsimp [ρ₀]
    have hmin := min_le_left 1 (min EB.ε₀ εweight)
    nlinarith
  have hρε₀ : ρ₀ ≤ EB.ε₀ := by
    dsimp [ρ₀]
    have hmin := min_le_right 1 (min EB.ε₀ εweight)
    have hmin' := min_le_left EB.ε₀ εweight
    nlinarith [EB.ε₀_pos.le, hεweight.le]
  have hρεweight : ρ₀ ≤ εweight := by
    dsimp [ρ₀]
    have hmin := min_le_right 1 (min EB.ε₀ εweight)
    have hmin' := min_le_right EB.ε₀ εweight
    nlinarith [EB.ε₀_pos.le, hεweight.le]
  let Jℝ : ℝ := (J : ℝ)
  let Qℝ : ℝ := (EB.N : ℝ)
  let Dnat : ℕ := m + 1 + EB.N
  let Dℝ : ℝ := (Dnat : ℝ)
  let cL : ℝ := Qℝ + 2 * Jℝ * Dℝ
  let cDelta : ℝ := Qℝ + 2 * Jℝ * Qℝ
  let cScale : ℝ := EB.c * (1 + 2 * Jℝ)
  let Cfirst : ℝ := max 1 (3 * B * Cw * max 1 EB.M)
  let A₀ : ℝ := Real.log Cfirst + Jℝ * Real.log (Jℝ + 1) +
    2 * Jℝ * (-Real.log ρ₀ + Dℝ * (Real.log EB.C₀ + Real.log Cpt)) + cL
  have hCfirst1 : 1 ≤ Cfirst := le_max_left _ _
  have hlogCfirst : 0 ≤ Real.log Cfirst := Real.log_nonneg hCfirst1
  have hJbase : 1 ≤ Jℝ + 1 := by
    dsimp [Jℝ]
    have hNat : (1 : ℕ) ≤ J + 1 := by omega
    exact_mod_cast hNat
  have hlogJ : 0 ≤ Real.log (Jℝ + 1) := Real.log_nonneg hJbase
  have hlogRho : 0 ≤ -Real.log ρ₀ := by
    have h := Real.log_nonpos hρpos.le hρ1
    linarith
  have hlogC₀ : 0 ≤ Real.log EB.C₀ := Real.log_nonneg EB.C₀_ge_one
  have hlogCpt : 0 ≤ Real.log Cpt := Real.log_nonneg hCpt
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    have hinner : 0 ≤ Real.log EB.C₀ + Real.log Cpt := by linarith
    have hprod : 0 ≤ Dℝ * (Real.log EB.C₀ + Real.log Cpt) :=
      mul_nonneg (by positivity) hinner
    positivity
  have hcL : 0 ≤ cL := by dsimp [cL, Qℝ, Jℝ, Dℝ]; positivity
  have hcDelta : 0 ≤ cDelta := by dsimp [cDelta, Qℝ, Jℝ]; positivity
  have hcScale : 0 ≤ cScale := by
    dsimp [cScale, Jℝ]
    exact mul_nonneg EB.c_nonneg (by positivity)
  obtain ⟨T₀, Kabs, hT₀, hKabs, hAbsorb⟩ :=
    exists_log_absorb A₀ cL T.commonBound T.commonBound_positive
  obtain ⟨U, Hgeo, hGeoComp, hGeo⟩ :=
    weightedBandGrowth_geometryThreshold T X.nodes_pos T₀
  let Hfinal : RateThreshold m := ⟨Hgeo.comparisons ++ Hmargin.comparisons⟩
  have hFinalComp : ∀ e ∈ Hfinal.comparisons,
      ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hGeoComp e he
    · exact hMarginComp e he
  let Kfinal : ℝ := Kabs + cScale + cDelta * Ka
  have hKfinal : 0 ≤ Kfinal := by dsimp [Kfinal]; positivity
  refine ⟨Kfinal, Hfinal, hFinalComp, ?_⟩
  intro K H hK hKeep i sign' j' α' heq hp v hv z hz admitted hready
  have hpair : (sign', (⟨j'.castSucc, α'⟩ : PacketLabel m)) =
      (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) :=
    heq.symm.trans hlabel
  have hsigma : (⟨j'.castSucc, α'⟩ : PacketLabel m) = ⟨j.castSucc, α⟩ :=
    congrArg Prod.snd hpair
  have hidx : j'.castSucc = j.castSucc := (Sigma.mk.inj_iff.mp hsigma).1
  have hval : j'.val = j.val := by simpa using congrArg Fin.val hidx
  have hj : j' = j := Fin.ext hval
  subst j'
  have hsign' : sign' = sign := congrArg Prod.fst hpair
  subst sign'
  have hαeq : α' = α := eq_of_heq (Sigma.mk.inj_iff.mp hsigma).2
  subst α'
  have hreq : Rw.RequestedMainLabel sign ⟨j.castSucc, α⟩ := by
    have asked := hl
    rw [hlabel] at asked
    exact mem_requestedMainLabels.mp asked
  have hzroom : z ∈ ((T.test i).geometry.room sign j).domain :=
    BandRoom.belowSide_subset_domain _ hz
  have hjet := X.weighted_jet_eq array (hE i) hreq hactive admitted
  have hraw := (hjet.1 hν).2 v
  have hweighted := (hjet.1 hν).1
  rcases Set.mem_iUnion.mp hweighted with ⟨p, hp⟩
  rcases hp with ⟨hpABC, hExtractPlus⟩
  rcases hpABC with ⟨hpAB, hExtractZero⟩
  rcases hpAB with ⟨hAnnulus, hExtractMinus⟩
  let x₀ := (T.test i).input z
  have hreadyGeo : Hgeo.Ready (T.test i).path z.re := fun e he =>
    hready e (hKeep e (List.mem_append_left _ he))
  have hreadyMargin : Hmargin.Ready (T.test i).path z.re := fun e he =>
    hready e (hKeep e (List.mem_append_right _ he))
  obtain ⟨hLogs, hError, hGaps⟩ := hGeo i sign j z hzroom hreadyGeo
  have hGap : ∀ l : Fin m, j ≤ l →
      (T.test i).path.referenceLog l z.re ≤ (T.test i).path.referenceLog j z.re := by
    intro l hjl
    by_cases heq : l = j
    · subst l
      rfl
    · exact hGaps j l (lt_of_le_of_ne hjl (Ne.symm heq))
  rcases weightedBandGrowth_scaleGeometry X array T E' i sign j z hz hError hGap with
    ⟨L, W, s, hL, hLeq, hW, hWeq, hs, hsEq, hscales, hscaleBounds, hrealBounds, hbuffer⟩
  have hLready : T₀ ≤ L := by simpa [hLeq] using hLogs j
  have henter : 0 ≤ (T.test i).path.enteringExceptional j :=
    weightedBandGrowth_enteringExceptional_nonneg (T.test i).path j
  have hscaleExt : ∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W := by
    intro l hjl
    simpa [MixedWeightedChart.extension, FlagChartExtension.restrict, flagScales] using
      hscaleBounds l hjl
  have hOrd₀ : complexOrdinaryPart x₀ ∈ Metric.ball (fun q => (b q : ℂ)) X.radius := by
    have hOrd : complexOrdinaryPart x₀ ∈
        X.baseExtension.domain ∩ Metric.ball (complexify b) X.radius := by
      simpa [MixedWeightedChart.extension, FlagChartExtension.restrict] using hAnnulus.1
    change dist (complexOrdinaryPart x₀) (complexify b) < X.radius
    exact hOrd.2
  have hmargin := hMargin i z hzroom admitted hreadyMargin
  rcases hmargin with ⟨delta, hδ, hδ1, hPole, hlogδ⟩
  let r : ℝ := ρ₀ * delta ^ EB.N * Real.exp (-(EB.c * s)) /
    (EB.C₀ * Cpt * W) ^ Dnat
  have hradius := weightedBandGrowth_smallRadius (m := m)
    EB.N EB.C₀ EB.ε₀ EB.c W s delta Cpt εweight
    EB.C₀_ge_one EB.ε₀_pos EB.c_nonneg hW hs hδ hδ1 hCpt hεweight
  have hradius' : 0 < r ∧ r ≤ 1 ∧
      r ≤ poleCauchyRadius m EB.N EB.C₀ EB.ε₀ EB.c W s delta ∧
      r ≤ εweight / (Cpt * W) ^ (m + 1) := by
    simpa [r, ρ₀, Dnat] using hradius
  rcases hradius' with ⟨hr, hr1, hrPole, hrWeight⟩
  have hrWeightMotion : r ≤ εweight / (Cmotion * W) ^ (m + 1) := by
    have hbase : Cmotion * W ≤ Cpt * W :=
      mul_le_mul_of_nonneg_right (le_max_right Cweight Cmotion) (by linarith)
    have hden : (Cmotion * W) ^ (m + 1) ≤ (Cpt * W) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hbase _
    exact le_trans hrWeight
      (div_le_div_of_nonneg_left hεweight.le (by positivity) hden)
  let g : ComplexSpace (n + k) → ℂ := fun y =>
    (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
      X.baseExtension.background (complexOrdinaryPart y) X.binNode
  have hga : AnalyticOnNhd ℂ g (Metric.ball x₀ r) := by
    apply (weightedBandGrowth_analyticOnNhd_weightLog X).mono
    intro y hy
    have hdist : ‖y - x₀‖ < εweight / (Cmotion * W) ^ (m + 1) := by
      have hd := Metric.mem_ball.mp hy
      rw [dist_eq_norm] at hd
      exact lt_of_lt_of_le hd hrWeightMotion
    have hmove := hmotion j W εweight hW hεweight hεweight1 x₀ y hOrd₀ hscaleExt hdist
    exact hmove.1.1.1.1
  have hmod : ∀ y ∈ Metric.ball x₀ r,
      binModulus X.extension X.binNode y = Real.exp (g y).re := by
    intro y hy
    simpa [g] using weightedBandGrowth_binModulus_eq_exp X y
  have hosc : ∀ y ∈ Metric.ball x₀ r, ‖g y - g x₀‖ ≤ Real.log 2 := by
    intro y hy
    have hdist : ‖y - x₀‖ < εweight / (Cweight * W) ^ (m + 1) := by
      have hd := Metric.mem_ball.mp hy
      rw [dist_eq_norm] at hd
      have hbase : Cweight * W ≤ Cpt * W :=
        mul_le_mul_of_nonneg_right (le_max_left Cweight Cmotion) (by linarith)
      have hden : (Cweight * W) ^ (m + 1) ≤ (Cpt * W) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) hbase _
      have hrOsc : r ≤ εweight / (Cweight * W) ^ (m + 1) :=
        le_trans hrWeight (div_le_div_of_nonneg_left hεweight.le (by positivity) hden)
      exact lt_of_lt_of_le hd hrOsc
    exact hweightOsc x₀ W hW hOrd₀ hscaleBounds y hdist
  let U : Set (ComplexSpace (n + k)) := Metric.ball x₀ r ∩ X.binAnnulus p
  have hU : IsOpen U := by
    dsimp [U]
    exact Metric.isOpen_ball.inter (weightedBandGrowth_isOpenBinAnnulus X p)
  have hx₀U : x₀ ∈ U := ⟨Metric.mem_ball_self hr, hAnnulus⟩
  have hUball : U ⊆ Metric.ball x₀ r := inter_subset_left
  have hBinU : U ⊆ X.binAnnulus p := inter_subset_right
  let Mext : ℝ := EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s)
  have hMext : 0 ≤ Mext := by
    dsimp [Mext]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg EB.M_nonneg (pow_nonneg (by linarith) _))
        (pow_nonneg (inv_nonneg.mpr hδ.le) _))
      (Real.exp_nonneg _)
  have hExtractAnaBall : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      AnalyticOnNhd ℂ
        ((X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extract
          j.val j.isLt.le α) (Metric.ball x₀ r) := by
    intro q hq
    have hqeq : q = p - 1 ∨ q = p ∨ q = p + 1 := by simpa using hq
    have hqDomain : x₀ ∈
        (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extractDomain j.val := by
      rcases hqeq with hq | hq | hq
      · subst q
        exact hExtractMinus
      · subst q
        exact hExtractZero
      · subst q
        exact hExtractPlus
    have hqRange : binModulus X.extension X.binNode x₀ ∈ binRange q := by
      rcases hqeq with hq | hq | hq
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p - 1) (by omega) hAnnulus.2
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p) (by omega) hAnnulus.2
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p + 1) (by omega) hAnnulus.2
    have hprefix := EB.estimate q W s delta hW hs hδ hδ1 x₀ hqDomain hqRange
      hscaleBounds hrealBounds hPole
    exact hprefix.1.mono (Metric.ball_subset_ball hrPole)
  have hExtractBoundBall : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
      ∀ y ∈ Metric.ball x₀ r,
        ‖(X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extract
          j.val j.isLt.le α y‖ ≤ Mext := by
    intro q hq y hy
    have hqeq : q = p - 1 ∨ q = p ∨ q = p + 1 := by simpa using hq
    have hqDomain : x₀ ∈
        (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extractDomain j.val := by
      rcases hqeq with hq | hq | hq
      · subst q
        exact hExtractMinus
      · subst q
        exact hExtractZero
      · subst q
        exact hExtractPlus
    have hqRange : binModulus X.extension X.binNode x₀ ∈ binRange q := by
      rcases hqeq with hq | hq | hq
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p - 1) (by omega) hAnnulus.2
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p) (by omega) hAnnulus.2
      · subst q
        exact binOpen_subset_binRange (p := p) (q := p + 1) (by omega) hAnnulus.2
    have hprefix := EB.estimate q W s delta hW hs hδ hδ1 x₀ hqDomain hqRange
      hscaleBounds hrealBounds hPole
    have hy' : y ∈ Metric.ball x₀
        (poleCauchyRadius m EB.N EB.C₀ EB.ε₀ EB.c W s delta) :=
      Metric.ball_subset_ball hrPole hy
    simpa [Mext] using hprefix.2 y hy'
  have hValueBound := weightedBandGrowth_weightedValueCauchyBound X (X.charge α) hν
    (bandStage X.binNode j.val) j α p x₀ J r hr hr1 U hU hx₀U hUball hBinU
    hExtractAnaBall Mext hExtractBoundBall hMext g hga hmod hosc
  have hValueNorm := hValueBound v (Finset.le_sup (f := List.length) hv)
  have hNormExp :
      ‖complexIndependentJet v
        (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α) x₀‖ ≤
        Real.exp (A₀ + cL * L + cScale * s + cDelta * Real.log delta⁻¹) := by
    let Mbar : ℝ := max 1 EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s)
    let Pprod : ℝ := Cfirst * (Jℝ + 1) ^ J * W ^ EB.N * delta⁻¹ ^ EB.N *
      Real.exp (EB.c * s) * (r⁻¹) ^ (2 * J)
    have hδinv' : 1 ≤ delta⁻¹ := (one_le_inv₀ hδ).2 hδ1
    have hJpow1 : 1 ≤ (Jℝ + 1) ^ J := one_le_pow₀ hJbase
    have hWpow1 : 1 ≤ W ^ EB.N := one_le_pow₀ hW
    have hδpow1 : 1 ≤ delta⁻¹ ^ EB.N := one_le_pow₀ hδinv'
    have hscaleExp1 : 1 ≤ Real.exp (EB.c * s) := Real.one_le_exp (mul_nonneg EB.c_nonneg hs)
    have hrInv1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
    have hrInvPow1 : 1 ≤ (r⁻¹) ^ (2 * J) := one_le_pow₀ hrInv1
    have hPprod1 : 1 ≤ Pprod := by
      dsimp [Pprod]
      calc
        (1 : ℝ) ≤ Cfirst := hCfirst1
        _ ≤ Cfirst * (Jℝ + 1) ^ J := le_mul_of_one_le_right (by positivity) hJpow1
        _ ≤ Cfirst * (Jℝ + 1) ^ J * W ^ EB.N :=
          le_mul_of_one_le_right (by positivity) hWpow1
        _ ≤ Cfirst * (Jℝ + 1) ^ J * W ^ EB.N * delta⁻¹ ^ EB.N :=
          le_mul_of_one_le_right (by positivity) hδpow1
        _ ≤ Cfirst * (Jℝ + 1) ^ J * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s) :=
          le_mul_of_one_le_right (by positivity) hscaleExp1
        _ ≤ Cfirst * (Jℝ + 1) ^ J * W ^ EB.N * delta⁻¹ ^ EB.N *
              Real.exp (EB.c * s) * (r⁻¹) ^ (2 * J) :=
          le_mul_of_one_le_right (by positivity) hrInvPow1
    have hMbar1 : 1 ≤ Mbar := by
      dsimp [Mbar]
      calc
        (1 : ℝ) ≤ max 1 EB.M := le_max_left _ _
        _ ≤ max 1 EB.M * W ^ EB.N := le_mul_of_one_le_right (by positivity) hWpow1
        _ ≤ max 1 EB.M * W ^ EB.N * delta⁻¹ ^ EB.N :=
          le_mul_of_one_le_right (by positivity) hδpow1
        _ ≤ max 1 EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s) :=
          le_mul_of_one_le_right (by positivity) hscaleExp1
    have hMextLe : Mext ≤ Mbar := by
      dsimp [Mext, Mbar]
      calc
        EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s) =
            EB.M * (W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s)) := by ring
        _ ≤ max 1 EB.M * (W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 EB.M) (by positivity)
        _ = max 1 EB.M * W ^ EB.N * delta⁻¹ ^ EB.N * Real.exp (EB.c * s) := by ring
    have hMextMax : max 1 Mext ≤ Mbar := max_le hMbar1 hMextLe
    let Qjet : ℝ := ((Jℝ + 1) / r) ^ J
    have hNormProduct :
        ‖complexIndependentJet v
          (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α) x₀‖ ≤
          Pprod := by
      have hNormMbar :
          ‖complexIndependentJet v
            (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α) x₀‖ ≤
            3 * B * (Cw / r ^ J) * (Mbar * Qjet) := by
        have hQjet : 0 ≤ Qjet := by dsimp [Qjet]; positivity
        have hinner : max 1 Mext * Qjet ≤ Mbar * Qjet :=
          mul_le_mul_of_nonneg_right hMextMax hQjet
        exact hValueNorm.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
      have hpowMerge : (r⁻¹) ^ J * (r⁻¹) ^ J = (r⁻¹) ^ (2 * J) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        _ ≤ 3 * B * (Cw / r ^ J) * (Mbar * Qjet) := hNormMbar
        _ = (3 * B * Cw * max 1 EB.M) * (Jℝ + 1) ^ J * W ^ EB.N *
            delta⁻¹ ^ EB.N * Real.exp (EB.c * s) * ((r⁻¹) ^ J * (r⁻¹) ^ J) := by
          dsimp [Mbar, Mext, Jℝ, Qjet]
          simp only [div_eq_mul_inv, div_pow, inv_pow, mul_pow]
          ring
        _ = (3 * B * Cw * max 1 EB.M) * (Jℝ + 1) ^ J * W ^ EB.N *
            delta⁻¹ ^ EB.N * Real.exp (EB.c * s) * (r⁻¹) ^ (2 * J) := by
          rw [hpowMerge]
        _ ≤ Pprod := by
          have hrest : 0 ≤ (Jℝ + 1) ^ J * W ^ EB.N * delta⁻¹ ^ EB.N *
              Real.exp (EB.c * s) * (r⁻¹) ^ (2 * J) := by positivity
          have hmul := mul_le_mul_of_nonneg_right
            (le_max_right 1 (3 * B * Cw * max 1 EB.M)) hrest
          simpa only [Pprod, Cfirst, mul_assoc] using hmul
    have hrEq : r = ρ₀ * delta ^ EB.N * Real.exp (-(EB.c * s)) /
        (EB.C₀ * Cpt * W) ^ (m + 1 + EB.N) := by
      dsimp [r, Dnat]
    have hlogRadius := weightedBandGrowth_logInv_smallRadius (Q := EB.N) (D := Dnat)
      hL EB.c_nonneg hs hρpos hδ
      (lt_of_lt_of_le zero_lt_one EB.C₀_ge_one)
      (lt_of_lt_of_le zero_lt_one hCpt) (lt_of_lt_of_le zero_lt_one hW) hWeq hrEq
    have hlogPprod : Real.log Pprod = A₀ + cL * L + cScale * s +
        cDelta * Real.log delta⁻¹ := by
      dsimp [Pprod]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
      rw [hWeq, Real.log_exp, hlogRadius]
      dsimp [A₀, cL, cScale, cDelta, Jℝ, Qℝ, Dℝ] at *
      push_cast
      ring
    have hPpos : 0 < Pprod := lt_of_lt_of_le zero_lt_one hPprod1
    have hPexp : Pprod = Real.exp (A₀ + cL * L + cScale * s + cDelta * Real.log delta⁻¹) := by
      rw [← Real.exp_log hPpos, hlogPprod]
    exact hNormProduct.trans_eq hPexp
  have hδinv : 1 ≤ delta⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hA_nonneg : 0 ≤ A₀ + cL * L + cScale * s + cDelta * Real.log delta⁻¹ := by
    have hδlog : 0 ≤ Real.log delta⁻¹ := Real.log_nonneg hδinv
    positivity
  have hlogValue := weightedBandGrowth_logPlusNorm_le_of_norm_le_exp hA_nonneg hNormExp
  have hLAbsorb := hAbsorb L s (T.test i).geometry.sidePower hLready
    (T.test i).geometry.sidePower_upper hbuffer
  have hlogMargin : Real.log delta⁻¹ ≤ Ka * s +
      Ka * (T.test i).path.enteringExceptional j := by
    simpa [hsEq] using hlogδ
  have hAfinal : A₀ + cL * L + cScale * s + cDelta * Real.log delta⁻¹ ≤
      Kfinal * s + Kfinal * (T.test i).path.enteringExceptional j := by
    have hdeltaMul := mul_le_mul_of_nonneg_left hlogMargin (mul_nonneg hcDelta hKa)
    dsimp [Kfinal]
    nlinarith [hLAbsorb, hKabs, hcScale, hcDelta, hKa, henter]
  have hfinal0 : logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet v z) ≤
      Kfinal * (((T.test i).geometry.determination sign j).scale j z).re +
        Kfinal * (T.test i).path.enteringExceptional j := by
    rw [hraw]
    calc
      logPlusNorm (complexIndependentJet v
        (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α) x₀)
          ≤ A₀ + cL * L + cScale * s + cDelta * Real.log delta⁻¹ := hlogValue
      _ ≤ Kfinal * s + Kfinal * (T.test i).path.enteringExceptional j := hAfinal
      _ = Kfinal * (((T.test i).geometry.determination sign j).scale j z).re +
          Kfinal * (T.test i).path.enteringExceptional j := by rw [hsEq]
  have hscaleNonneg : 0 ≤ (((T.test i).geometry.determination sign j).scale j z).re := by
    rw [← hsEq]
    exact hs
  have hfinal : logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet v z) ≤
      K * (((T.test i).geometry.determination sign j).scale j z).re +
        K * (T.test i).path.enteringExceptional j := by
    exact hfinal0.trans (add_le_add
      (mul_le_mul_of_nonneg_right hK hscaleNonneg)
      (mul_le_mul_of_nonneg_right hK henter))
  exact hfinal

set_option maxHeartbeats 1000000 in
private theorem weightedBandGrowth_label_eventually
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (l : Bool × PacketLabel m) (hl : l ∈ requestedMainLabels (X.plan array R').working) :
    EventuallyInThreshold T (fun K H =>
      weightedBandGrowth_LabelProperty X array R' T E' l hl K H) := by
  classical
  let W := (X.plan array R').working
  have htrivial (hfalse : ∀ (i : ι) sign (j : Fin m) (α : Space j.val),
      l = (sign, ⟨j.castSucc, α⟩) → X.LabelWeighted array sign j α → False) :
      EventuallyInThreshold T (fun K H =>
        weightedBandGrowth_LabelProperty X array R' T E' l hl K H) := by
    refine ⟨0, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro K H hK hKeep i sign j α heq hp v hv z hz admitted hready
      exact False.elim (hfalse i sign j α heq hp)
  by_cases hband : l.2.1.val < m
  · let j₀ : Fin m := ⟨l.2.1.val, hband⟩
    let α₀ : Space j₀.val := l.2.2
    have hcanon : l = (l.1, ⟨j₀.castSucc, α₀⟩) := by
      apply Prod.ext rfl
      apply Sigma.ext
      · exact Fin.ext rfl
      · rfl
    by_cases hactive : X.LabelWeighted array l.1 j₀ α₀
    · by_cases hν : 0 ≤ X.charge α₀
      · have hreq : W.RequestedMainLabel l.1 ⟨j₀.castSucc, α₀⟩ := by
          have asked := hl
          rw [hcanon] at asked
          exact mem_requestedMainLabels.mp asked
        have hlead : X.lead < j₀ := hactive.2.2.1
        have hbin : j₀.val < X.binLimit := hactive.2.2.2
        obtain ⟨hside, M, pw, εm, hcontrolled⟩ :=
          X.planChartControlled_local array R' T E'
        by_cases hmerom : j₀ ≤ X.binNode
        · obtain ⟨Hband, hbandChart, hband⟩ :=
            X.pole_band (X.charge α₀) hν j₀ hlead hmerom W hside M pw εm
          obtain ⟨Ka, Hang, hKa, hangularChart, hang⟩ :=
            X.pole_angular (X.charge α₀) hν j₀ hlead hmerom W hside M pw εm
          let Hmargin : RateThreshold m := ⟨Hband.comparisons ++ Hang.comparisons⟩
          have hMarginChart : ∀ e ∈ Hmargin.comparisons, ChartComparison e := by
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact hbandChart e he
            · exact hangularChart e he
          have hMarginComp : ∀ e ∈ Hmargin.comparisons,
              ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
            intro e he
            obtain ⟨t, ht, heq⟩ := weightedBandGrowth_chartComparison_mem T
              (hMarginChart e he)
            exact ⟨t, ht, heq⟩
          have hMargin : ∀ i z, z ∈ ((T.test i).geometry.room l.1 j₀).domain →
              z ∈ (E' i).domain l.1 ⟨j₀.castSucc, α₀⟩ →
              Hmargin.Ready (T.test i).path z.re →
              ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
                (bandStage X.binNode j₀.val = false →
                  weightedBandGrowth_PolePremise X (X.charge α₀) hν j₀
                    ((T.test i).input z) delta) ∧
                Real.log delta⁻¹ ≤ Ka *
                    (((T.test i).geometry.determination l.1 j₀).scale j₀ z).re +
                  Ka * (T.test i).path.enteringExceptional j₀ := by
            intro i z hzroom admitted hready
            have hReadyBand : Hband.Ready (T.test i).path z.re := fun e he =>
              hready e (List.mem_append_left _ he)
            have hReadyAngular : Hang.Ready (T.test i).path z.re := fun e he =>
              hready e (List.mem_append_right _ he)
            have hjet := X.weighted_jet_eq array (hE i) hreq hactive admitted
            have hweighted := (hjet.1 hν).1
            have hstage : bandStage X.binNode j₀.val = false := by
              simp [bandStage]
              omega
            have hweightedFalse : (T.test i).input z ∈
                X.weightedDomain (X.charge α₀) hν false j₀.val := by
              simpa [hstage] using hweighted
            rcases Set.mem_iUnion.mp hweightedFalse with ⟨p, hp⟩
            have hrawDomain : (T.test i).input z ∈
                (((X.basePres (X.charge α₀) hν).withRoomValue
                  (X.room (X.charge α₀) hν false p)
                  (X.room_open (X.charge α₀) hν false p)
                  (X.value (X.charge α₀) hν false p)
                  (X.value_analytic (X.charge α₀) hν false p)).restrictBall
                  X.radius X.radius_pos).extractDomain j₀.val := by
              exact hp.1.2
            have hPremise : ChartTestRooms
                (X.baseExtension.restrict X.radius X.radius_pos) (T.test i) := hrooms i
            have hregular := hband (T.test i) (hcontrolled i) l.1 z hzroom hReadyBand hPremise
            obtain ⟨delta, hδ, hδ1, hsep, hlog, hfringe⟩ :=
              hang (T.test i) (hcontrolled i) l.1 z hzroom hReadyAngular hPremise
            refine ⟨delta, hδ, hδ1, ?_, hlog⟩
            intro _
            exact ⟨hregular.1, hregular.2, hsep⟩
          exact weightedBandGrowth_activeLabel_eventually_of_margin X array R' T seed E' hE l hl
            l.1 j₀ α₀ hcanon hactive hν hlead hbin Ka hKa Hmargin hMarginComp hMargin
        · let Hmargin : RateThreshold m := ⟨[]⟩
          have hstage : bandStage X.binNode j₀.val = true := by
            simp [bandStage]
            omega
          have hMarginComp : ∀ e ∈ Hmargin.comparisons,
              ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
            intro e he
            simp [Hmargin] at he
          have hMargin : ∀ i z, z ∈ ((T.test i).geometry.room l.1 j₀).domain →
              z ∈ (E' i).domain l.1 ⟨j₀.castSucc, α₀⟩ →
              Hmargin.Ready (T.test i).path z.re →
              ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
                (bandStage X.binNode j₀.val = false →
                  weightedBandGrowth_PolePremise X (X.charge α₀) hν j₀
                    ((T.test i).input z) delta) ∧
                Real.log delta⁻¹ ≤ 0 *
                    (((T.test i).geometry.determination l.1 j₀).scale j₀ z).re +
                  0 * (T.test i).path.enteringExceptional j₀ := by
            intro i z hzroom admitted hready
            refine ⟨1, by norm_num, by norm_num, ?_, by simp⟩
            intro hfalse
            rw [hstage] at hfalse
            contradiction
          exact weightedBandGrowth_activeLabel_eventually_of_margin X array R' T seed E' hE l hl
            l.1 j₀ α₀ hcanon hactive hν hlead hbin 0 (by norm_num) Hmargin hMarginComp hMargin
      · refine ⟨0, ⟨[]⟩, ?_, ?_⟩
        · intro e he
          simp at he
        · intro K H hK hKeep i sign j α heq hp v hv z hz admitted hready
          obtain ⟨hsign, hj, hα⟩ := weightedBandGrowth_labelComponents l hband heq
          subst sign
          subst j
          have hαeq : α = l.2.2 := eq_of_heq hα
          subst α
          have hreq : W.RequestedMainLabel l.1 ⟨j₀.castSucc, α₀⟩ := by
            have asked := hl
            rw [hcanon] at asked
            exact mem_requestedMainLabels.mp asked
          have hzroom : z ∈ ((T.test i).geometry.room l.1 j₀).domain :=
            BandRoom.belowSide_subset_domain _ hz
          have hjet := X.weighted_jet_eq array (hE i) hreq hactive admitted
          have hraw := hjet.2 hν v
          rw [hraw]
          have hret := (T.test i).geometry.retained_buffer l.1 j₀ j₀ z le_rfl hzroom
          have hnum : 0 < (T.test i).path.scale j₀ z.re := by
            rw [FreePath.scale]
            exact Real.exp_pos _
          have hden : 0 < (1 + (T.test i).path.referenceLog j₀ z.re) ^
              (T.test i).geometry.bufferPower :=
            pow_pos (by linarith [((T.test i).geometry.reference_positive
              l.1 j₀ j₀ z.re hzroom.1)]) _
          have hscale : 0 ≤ (((T.test i).geometry.determination l.1 j₀).scale j₀ z).re :=
            (lt_of_lt_of_le (div_pos hnum hden) hret).le
          have henter : 0 ≤ (T.test i).path.enteringExceptional j₀ :=
            weightedBandGrowth_enteringExceptional_nonneg (T.test i).path j₀
          have hbound : 0 ≤ K * (((T.test i).geometry.determination l.1 j₀).scale j₀ z).re +
              K * (T.test i).path.enteringExceptional j₀ :=
            add_nonneg (mul_nonneg hK hscale) (mul_nonneg hK henter)
          simpa [logPlusNorm] using hbound
    · have hfalse : ∀ (i : ι) sign (j : Fin m) (α : Space j.val),
          l = (sign, ⟨j.castSucc, α⟩) → X.LabelWeighted array sign j α → False := by
        intro i sign j α heq hp
        obtain ⟨hsign, hj, hα⟩ := weightedBandGrowth_labelComponents l hband heq
        subst sign
        subst j
        have hαeq : α = l.2.2 := eq_of_heq hα
        subst α
        exact hactive hp
      exact htrivial hfalse
  · exact htrivial (by
      intro i sign j α heq hp
      have hval := congrArg (fun q : Bool × PacketLabel m => q.2.1.val) heq
      exact hband (hval.trans_lt j.isLt))

/-- Source: `08-mixed.tex:579–610,664–675`.

Bound each active bin with the retained meromorphic pole-margin estimates and fixed jets. Its logarithmic pole loss is O(f_j+log(2+Lambda_(j-1))); use the permitted flag exceptional-speed bound to retain K*enteringExceptional j. Sum at most three active bins with the weight-jet bounds. Do not absorb the entering constant into Re Z_j.
Constants: finite request, common threshold and bound across the original family and all bins. -/
theorem MixedWeightedChart.weightedBandGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i)) :
    EventuallyInThreshold T (fun K H => 0 ≤ K ∧ RawBandBoundOn T E' (X.LabelWeighted array) K H) := by
  classical
  let W := (X.plan array R').working
  have hLabels : EventuallyInThreshold T (fun K H =>
      ∀ l (hl : l ∈ (requestedMainLabels W).toList),
        weightedBandGrowth_LabelProperty X array R' T E' l
          (Finset.mem_toList.mp hl) K H) := by
    apply weightedBandGrowth_eventuallyForallMem T (requestedMainLabels W).toList
      (fun l hl K H => weightedBandGrowth_LabelProperty X array R' T E' l
        (Finset.mem_toList.mp hl) K H)
    intro l hl
    exact weightedBandGrowth_label_eventually X array R' T seed E' hE hrooms l
      (Finset.mem_toList.mp hl)
  have hNonneg : EventuallyInThreshold T (fun K _ => 0 ≤ K) := by
    refine ⟨0, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro K H hK hKeep
      exact hK
  rcases weightedBandGrowth_eventuallyAnd T hNonneg hLabels with
    ⟨K₀, H₀, hcomp, hBoth⟩
  refine ⟨K₀, H₀, hcomp, ?_⟩
  intro K H hK hKeep
  rcases hBoth K H hK hKeep with ⟨hKnonneg, hAll⟩
  refine ⟨hKnonneg, ?_⟩
  intro i sign j α hl hp v hv z hz admitted hready
  let l : Bool × PacketLabel m := (sign, ⟨j.castSucc, α⟩)
  have hlList : l ∈ (requestedMainLabels W).toList := Finset.mem_toList.mpr (mem_requestedMainLabels.mpr hl)
  exact hAll l hlList i sign j α rfl hp v hv z hz admitted hready

end Hilbert16.MixedLayers
