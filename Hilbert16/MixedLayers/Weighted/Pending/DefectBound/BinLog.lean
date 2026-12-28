import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
/-! # Holomorphic logarithms of the bin modulus -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

theorem scaleStep_stable (F : FlagSignature m k)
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

theorem scale_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := by
    intro j
    exact scaleStep_stable F B X m j (by omega)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm

theorem analyticAt_complexOrdinaryPart
    (x : ComplexSpace (n + k)) : AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

theorem analyticAt_complexFreePart
    (x : ComplexSpace (n + k)) : AnalyticAt ℂ complexFreePart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x

theorem analyticAt_flagScales (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  exact analyticAt_pi_iff.mpr (fun l => analyticOnNhd_flagScales E l x hx)

theorem analyticAt_weightLog (X : MixedWeightedChart word A)
    (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ X.baseExtension.domain) :
    AnalyticAt ℂ
      (fun y => (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode) x := by
  have hs := analyticAt_flagScales X.baseExtension x hx
  have hsum : AnalyticAt ℂ
      (fun y : ComplexSpace (n + k) =>
        ∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) x :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hs) l)
  have hbg : AnalyticAt ℂ
      (fun y => X.baseExtension.background (complexOrdinaryPart y) X.binNode) x :=
    (X.baseExtension.background_analytic X.binNode _ hx).comp
      (analyticAt_complexOrdinaryPart x)
  exact hsum.add hbg

theorem analyticOnNhd_weightLog
    (X : MixedWeightedChart word A) :
    AnalyticOnNhd ℂ
      (fun y => (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode)
      {y | complexOrdinaryPart y ∈ X.baseExtension.domain} := by
  intro y hy
  exact analyticAt_weightLog X y hy

theorem binModulus_eq_exp
    (X : MixedWeightedChart word A) (y : ComplexSpace (n + k)) :
    binModulus X.extension X.binNode y = Real.exp
      ((∑ l : Fin m, (F.coefficient X.binNode l : ℂ) *
        flagScales X.baseExtension y l) +
          X.baseExtension.background (complexOrdinaryPart y) X.binNode).re := by
  have hdep := scale_dependent F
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

theorem continuous_complexOrdinaryPart :
    Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

theorem isOpenBinAnnulus
    (X : MixedWeightedChart word A) (p : ℤ) : IsOpen (X.binAnnulus p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change complexOrdinaryPart x ∈ X.extension.domain ∧
    binModulus X.extension X.binNode x ∈ binOpen p at hx
  have hOrd : {y : ComplexSpace (n + k) | complexOrdinaryPart y ∈ X.extension.domain} ∈ 𝓝 x :=
    (X.extension.domain_open.preimage continuous_complexOrdinaryPart).mem_nhds
      hx.1
  have hsc := analyticAt_flagScales X.extension x hx.1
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

theorem contDiffWeightOnBinAnnulus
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
  have hlog := analyticAt_weightLog X x hxbase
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
        exact binModulus_eq_exp X y]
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

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
