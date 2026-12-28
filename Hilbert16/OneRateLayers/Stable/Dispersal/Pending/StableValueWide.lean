import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.LayerValueWide
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The stable value is analytic on the wide room

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

private theorem stableBox_isOpen (T : StableSpec) (inputRadius parameterRadius : ℝ) :
    IsOpen (stableBoundedBox T inputRadius parameterRadius) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const)

private theorem stableChargeDerivative_analyticOnNhd {U : Set (StableBoundedPoint S)}
    (hU : IsOpen U) (v : StableArguments S.ordinaryDimension)
    (c : ℕ → ℕ → StableBoundedPoint S → ℂ)
    (hc : ∀ k j, AnalyticOnNhd ℂ (c k j) U) (k j : ℕ) :
    AnalyticOnNhd ℂ (stableChargeDerivative v c k j) U := by
  intro w hw
  have hck := hc k j w hw
  have hprevious : AnalyticAt ℂ (fun x =>
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) w := by
    by_cases hj : j = 0
    · simp only [ite_eq_left hj]
      exact analyticAt_const
    · simp only [ite_eq_right hj]
      exact analyticAt_const.mul (hc k (j - 1) w hw)
  have hsum : AnalyticAt ℂ (fun x =>
      -(k : ℂ) * c k j x +
        (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) w :=
    (analyticAt_const.mul hck).add hprevious
  have hderiv : AnalyticAt ℂ (fun x =>
      fderiv ℂ (c k j) x (stableBoundedDirection v)) w :=
    ((ContinuousLinearMap.apply ℂ ℂ (stableBoundedDirection v)).analyticAt _).comp
      ((hc k j).fderiv_of_isOpen hU w hw)
  change AnalyticAt ℂ (fun x =>
    (v.1 : ℂ) * (-(k : ℂ) * c k j x +
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) +
      fderiv ℂ (c k j) x (stableBoundedDirection v)) w
  exact (analyticAt_const.mul hsum).add hderiv

private theorem stableJetCoefficient_analyticOnNhd (X : StableChargeDescription Φ)
    (word : List (Fin a)) :
    ∀ i j, AnalyticOnNhd ℂ (stableJetCoefficient C word X.coefficient i j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  let U := stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
  have hU : IsOpen U := stableBox_isOpen S _ _
  induction word with
  | nil =>
      intro i j
      exact X.analytic i j
  | cons r rest ih =>
      intro i j
      exact stableChargeDerivative_analyticOnNhd hU (C.layout (Pi.single r 1))
        (stableJetCoefficient C rest X.coefficient) ih i j

private theorem stableTripleJetCoefficient_analyticOnNhd (X : StableChargeDescription Φ)
    (word : List (Fin a)) (κ : ℕ) :
    ∀ l j, AnalyticOnNhd ℂ (stableTripleJetCoefficient C word X.coefficient κ l j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  intro l j
  by_cases hl : l = 0
  · subst hl
    have hfun : stableTripleJetCoefficient C word X.coefficient κ 0 j
        = stableJetCoefficient C word X.coefficient κ j := by
      funext w
      show (if (0 : ℕ) = 0 then stableJetCoefficient C word X.coefficient κ j w else 0)
        = stableJetCoefficient C word X.coefficient κ j w
      exact ite_eq_left rfl
    rw [hfun]
    exact stableJetCoefficient_analyticOnNhd (C := C) (B := B) X word κ j
  · have hzero : stableTripleJetCoefficient C word X.coefficient κ l j = fun _ => 0 := by
      funext w
      simp [stableTripleJetCoefficient, hl]
    rw [hzero]
    intro w _
    exact analyticAt_const

private theorem analyticAt_stableTheta {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Y.ordinaryDomain) : AnalyticAt ℂ (stableTheta Y) y := by
  have hclockDom : y.2 ∈ Y.clock.domain := by
    change y.2 ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hy
    exact hy.1.2
  have hsmall : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y :=
    analyticAt_fst
  have hratio : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z.1 (stableRatioIndex l)) y :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hsmall) (stableRatioIndex l))
  have hclock : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value z.2) y :=
    (Y.clock.analytic _ hclockDom).comp analyticAt_snd
  have hcoord : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 2) y :=
    (analyticAt_pi_iff.mp hsmall) 2
  have hcorrection : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        Y.clock.value z.2 * z.1 2) y :=
    hclock.mul hcoord
  change AnalyticAt ℂ (fun z =>
    (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z.1 (stableRatioIndex l)) +
      Y.clock.value z.2 * z.1 2) y
  exact hratio.add hcorrection

private theorem analyticAt_stableBoundedPointAt {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => stableBoundedPointAt Y z) w := by
  change w ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hw
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : w ∈ (Y.bounded j).domain := Set.mem_iInter.mp hw.2 j
    exact (Y.bounded j).analytic _ hj
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × StableBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := stableComplexLayout C
        map_add' := by
          intro x z
          simp [stableComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [stableComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        stableComplexLayout C (fun j => (Y.bounded j).value z)) w :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hpart : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ (fun z =>
    (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w
  exact hpart

/- Proof sketch. As `analyticOnNhd_stableValue` (Pending/StableValueAnalytic.lean), whose sketch applies verbatim: on `stableWideRoom` still `‖stableTheta Y y‖ < 1/2`, so `1 + Θ ≠ 0` and `AnalyticAt.inv` applies; coefficients analytic on the doubled library box (`X.analytic`, `AnalyticOnNhd.fderiv` through `stableChargeDerivative`), the bounded point analytic on `Y.ordinaryDomain`, coordinates and `stableTheta` polynomial in `y.1` and `Y.clock.value y.2`. -/
/-- The charge-`κ` inverse-degree-`d` part of the derived description is analytic on the wide room. Source: `07-regular.tex:459–476`. -/
theorem analyticOnNhd_stableValue_wide (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ) :
    AnalyticOnNhd ℂ (stableValue X C word Y κ d) (stableWideRoom (B := B) Y) := by
  intro y hy
  have htheta := analyticAt_stableTheta Y y hy.1
  have hsmall : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y := analyticAt_fst
  have hcoord0 : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 0) y :=
    (analyticAt_pi_iff.mp hsmall) 0
  have hcoord1 : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 1) y :=
    (analyticAt_pi_iff.mp hsmall) 1
  have hcoord2 : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 2) y :=
    (analyticAt_pi_iff.mp hsmall) 2
  have hunit : AnalyticAt ℂ (fun z => 1 + stableTheta Y z) y :=
    analyticAt_const.add htheta
  have hunit_ne : 1 + stableTheta Y y ≠ 0 := by
    intro hz
    have htheta_eq : stableTheta Y y = -1 := by linear_combination hz
    have htheta_bound := hy.2.2
    rw [htheta_eq, norm_neg, norm_one] at htheta_bound
    norm_num at htheta_bound
  have hinv : AnalyticAt ℂ (fun z => (1 + stableTheta Y z)⁻¹) y :=
    hunit.inv hunit_ne
  have hcoeffAll := stableTripleJetCoefficient_analyticOnNhd (C := C) (B := B) X word κ
  have hcoeff : ∀ ℓ ∈ Finset.range (κ + 1),
      AnalyticAt ℂ
        (fun z => stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedPointAt Y z.2)) y := by
    intro ℓ _
    have hcoeffAt : AnalyticAt ℂ
        (stableTripleJetCoefficient C word X.coefficient κ ℓ d)
        (stableBoundedPointAt Y y.2) :=
      hcoeffAll ℓ d (stableBoundedPointAt Y y.2) hy.2.1
    have hcoeffOrdinary : AnalyticAt ℂ
        (fun w : ComplexSpace n =>
          stableTripleJetCoefficient C word X.coefficient κ ℓ d (stableBoundedPointAt Y w)) y.2 :=
      hcoeffAt.comp (analyticAt_stableBoundedPointAt Y y.2 hy.1)
    exact hcoeffOrdinary.comp analyticAt_snd
  have hterm : ∀ ℓ ∈ Finset.range (κ + 1), AnalyticAt ℂ
      (fun z =>
        stableTripleJetCoefficient C word X.coefficient κ ℓ d (stableBoundedPointAt Y z.2) *
          z.1 0 ^ (κ - ℓ) *
          ((stableLeadCoeff A : ℂ) * z.1 1 * (1 + stableTheta Y z)) ^ ℓ *
          (z.1 2 * (1 + stableTheta Y z)⁻¹) ^ d) y := by
    intro ℓ hℓ
    have hc := hcoeff ℓ hℓ
    have hbase : AnalyticAt ℂ
        (fun z => (stableLeadCoeff A : ℂ) * z.1 1 * (1 + stableTheta Y z)) y := by
      exact (analyticAt_const.mul hcoord1).mul hunit
    have hden : AnalyticAt ℂ (fun z => z.1 2 * (1 + stableTheta Y z)⁻¹) y :=
      hcoord2.mul hinv
    exact ((hc.mul (hcoord0.pow (κ - ℓ))).mul (hbase.pow ℓ)).mul (hden.pow d)
  unfold stableValue
  exact Finset.analyticAt_fun_sum _ fun ℓ hℓ => hterm ℓ hℓ

end Hilbert16.OneRateLayers
