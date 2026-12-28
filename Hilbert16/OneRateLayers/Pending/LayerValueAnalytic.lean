import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
/-!
# The layer presentation is analytic on its room
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

private theorem layerChargeDerivative_analyticOnNhd {U : Set (LayerBoundedPoint S)}
    (hU : IsOpen U) (v : LayerArguments S.left.count S.right.count S.ordinaryDimension)
    (c : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ)
    (hc : ∀ k l j, AnalyticOnNhd ℂ (c k l j) U) (k l j : ℕ) :
    AnalyticOnNhd ℂ (layerChargeDerivative v c k l j) U := by
  intro w hw
  have hck := hc k l j w hw
  have hprevious : AnalyticAt ℂ (fun x =>
      (if j = 0 then 0 else
        ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) x)) w := by
    by_cases hj : j = 0
    · simp [hj]
      exact analyticAt_const
    · simp [hj]
      exact analyticAt_const.mul (hc k l (j - 1) w hw)
  have hsum : AnalyticAt ℂ (fun x =>
      -(k : ℂ) * c k l j x +
        (if j = 0 then 0 else
          ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) x)) w := by
    exact (analyticAt_const.mul hck).add hprevious
  have hderiv : AnalyticAt ℂ (fun x =>
      fderiv ℂ (c k l j) x (layerBoundedDirection v)) w := by
    exact ((ContinuousLinearMap.apply ℂ ℂ (layerBoundedDirection v)).analyticAt _).comp
      ((hc k l j).fderiv_of_isOpen hU w hw)
  change AnalyticAt ℂ (fun x =>
    (v.1 : ℂ) * (-(k : ℂ) * c k l j x +
      (if j = 0 then 0 else
        ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) x)) +
      fderiv ℂ (c k l j) x (layerBoundedDirection v)) w
  exact (analyticAt_const.mul hsum).add hderiv

private theorem layerJetCoefficient_analyticOnNhd (X : LayerChargeDescription Φ)
    (word : List (Fin a)) :
    ∀ i l j, AnalyticOnNhd ℂ (layerJetCoefficient C word X.coefficient i l j)
      (layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  let U := layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)
  have hU : IsOpen U := isOpen_layerBoundedBox S _ _ _
  induction word with
  | nil =>
      intro i l j
      exact X.analytic i l j
  | cons r rest ih =>
      intro i l j
      exact layerChargeDerivative_analyticOnNhd hU (C.layout (Pi.single r 1))
        (layerJetCoefficient C rest X.coefficient) ih i l j

private theorem analyticAt_layerTheta {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Y.ordinaryDomain) : AnalyticAt ℂ (layerTheta Y) y := by
  have hclockDom : y.2 ∈ Y.clock.domain := by
    change y.2 ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hy
    exact hy.1.2
  have hsmall : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y :=
    analyticAt_fst
  have hratio : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ l : Fin m, (layerRatioCoeff A l : ℂ) * z.1 (layerRatioIndex l)) y :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hsmall) (layerRatioIndex l))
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
    (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * z.1 (layerRatioIndex l)) +
      Y.clock.value z.2 * z.1 2) y
  exact hratio.add hcorrection

private theorem analyticAt_layerBoundedPointAt {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => layerBoundedPointAt Y z) w := by
  change w ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hw
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : w ∈ (Y.bounded j).domain := Set.mem_iInter.mp hw.2 j
    exact (Y.bounded j).analytic _ hj
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × LayerBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := layerComplexLayout C
        map_add' := by
          intro x z
          simp [layerComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [layerComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        layerComplexLayout C (fun j => (Y.bounded j).value z)) w :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hpart : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        (layerComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ (fun z =>
    (layerComplexLayout C (fun j => (Y.bounded j).value z)).2) w
  exact hpart

/- Proof sketch. `layerValue` is a finite sum over `ℓ ≤ κ` of products of: the derived coefficient
`layerJetCoefficient C word X.coefficient κ ℓ d` composed with `layerBoundedPointAt Y ∘ Prod.snd`
(the coefficients are analytic on the doubled library box: `X.analytic`, and `layerChargeDerivative`
keeps analyticity since `fderiv` of an analytic function is analytic, `AnalyticOnNhd.fderiv`; the
bounded point is analytic on `Y.ordinaryDomain` as a linear combination of `(Y.bounded j).value`), powers
of the coordinates `y.1 0`, `y.1 1`, `y.1 2` (continuous linear projections), and powers of
`1 + layerTheta Y y` and its inverse; on the room `‖layerTheta Y y‖ < 1/2`, so `1 + Θ ≠ 0` and
`AnalyticAt.inv` applies. `layerTheta` is analytic (linear in `y.1`, plus `Y.clock.value y.2` times
`y.1 2`). -/
/-- The charge-`κ` inverse-degree-`d` part of the derived description is analytic on the room.
Source: `07-regular.tex:459–476`. -/
theorem analyticOnNhd_layerValue (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ) :
    AnalyticOnNhd ℂ (layerValue X C word Y κ d) (layerRoom (B := B) Y) := by
  intro y hy
  have htheta := analyticAt_layerTheta Y y hy.1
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
  have hunit : AnalyticAt ℂ (fun z => 1 + layerTheta Y z) y :=
    analyticAt_const.add htheta
  have hunit_ne : 1 + layerTheta Y y ≠ 0 := by
    intro hz
    have htheta_eq : layerTheta Y y = -1 := by linear_combination hz
    have htheta_bound := hy.2.2
    rw [htheta_eq, norm_neg, norm_one] at htheta_bound
    norm_num at htheta_bound
  have hinv : AnalyticAt ℂ (fun z => (1 + layerTheta Y z)⁻¹) y :=
    hunit.inv hunit_ne
  have hcoeffAll := layerJetCoefficient_analyticOnNhd (C := C) X word
  have hcoeff : ∀ ℓ ∈ Finset.range (κ + 1),
      AnalyticAt ℂ
        (fun z => layerJetCoefficient C word X.coefficient κ ℓ d
          (layerBoundedPointAt Y z.2)) y := by
    intro ℓ _
    have hcoeffAt : AnalyticAt ℂ
        (layerJetCoefficient C word X.coefficient κ ℓ d)
        (layerBoundedPointAt Y y.2) :=
      hcoeffAll κ ℓ d (layerBoundedPointAt Y y.2) hy.2.1
    have hcoeffOrdinary : AnalyticAt ℂ
        (fun w : ComplexSpace n =>
          layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y w)) y.2 :=
      hcoeffAt.comp (analyticAt_layerBoundedPointAt Y y.2 hy.1)
    exact hcoeffOrdinary.comp analyticAt_snd
  have hterm : ∀ ℓ ∈ Finset.range (κ + 1), AnalyticAt ℂ
      (fun z =>
        layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y z.2) *
          z.1 0 ^ (κ - ℓ) *
          ((layerLeadCoeff A : ℂ) * z.1 1 * (1 + layerTheta Y z)) ^ ℓ *
          (z.1 2 * (1 + layerTheta Y z)⁻¹) ^ d) y := by
    intro ℓ hℓ
    have hc := hcoeff ℓ hℓ
    have hbase : AnalyticAt ℂ
        (fun z => (layerLeadCoeff A : ℂ) * z.1 1 * (1 + layerTheta Y z)) y := by
      exact (analyticAt_const.mul hcoord1).mul hunit
    have hden : AnalyticAt ℂ (fun z => z.1 2 * (1 + layerTheta Y z)⁻¹) y :=
      hcoord2.mul hinv
    exact ((hc.mul (hcoord0.pow (κ - ℓ))).mul (hbase.pow ℓ)).mul (hden.pow d)
  unfold layerValue
  exact Finset.analyticAt_fun_sum _ fun ℓ hℓ => hterm ℓ hℓ

end Hilbert16.OneRateLayers
