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
import Hilbert16.OneRateLayers.Pending.LayerValueAnalytic
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The stable presentation is analytic on its room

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

private theorem stableChargeDerivative_analyticOnNhd {S : StableSpec}
    {c : ℕ → ℕ → StableBoundedPoint S → ℂ} {U : Set (StableBoundedPoint S)}
    (hU : IsOpen U) (hc : ∀ k j, AnalyticOnNhd ℂ (c k j) U)
    (v : StableArguments S.ordinaryDimension) (k j : ℕ) :
    AnalyticOnNhd ℂ (stableChargeDerivative v c k j) U := by
  let dir : StableBoundedPoint S := stableBoundedDirection v
  have hderiv : AnalyticOnNhd ℂ (fun w => fderiv ℂ (c k j) w dir) U :=
    (ContinuousLinearMap.apply ℂ ℂ dir).comp_analyticOnNhd ((hc k j).fderiv_of_isOpen hU)
  change AnalyticOnNhd ℂ (fun w => (v.1 : ℂ) * (-(k : ℂ) * c k j w +
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)) +
      fderiv ℂ (c k j) w dir) U
  refine (analyticOnNhd_const.mul ?_).add hderiv
  by_cases hj : j = 0
  · subst hj
    refine AnalyticOnNhd.congr hU
      (analyticOnNhd_const (v := -(k : ℂ)).mul (hc k 0)) ?_
    intro w _
    simp
  · simp only [ite_eq_right hj]
    exact (analyticOnNhd_const.mul (hc k j)).add
      (analyticOnNhd_const.mul (hc k (j - 1)))

private theorem stableJetCoefficient_analyticOnNhd (X : StableChargeDescription Φ)
    (word : List (Fin a)) :
    ∀ i j, AnalyticOnNhd ℂ (stableJetCoefficient C word X.coefficient i j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  let U := stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
  have hU : IsOpen U := isOpen_stableBoundedBox S _ _
  induction word with
  | nil =>
      intro i j
      exact X.analytic i j
  | cons r rest ih =>
      intro i j
      exact stableChargeDerivative_analyticOnNhd hU ih (C.layout (Pi.single r 1)) i j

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

/- Proof sketch. `stableValue` is a finite sum over `ℓ ≤ κ` of products of: the derived coefficient
`stableTripleJetCoefficient C word X.coefficient κ ℓ d` composed with `stableBoundedPointAt Y ∘ Prod.snd`
(the coefficients are analytic on the doubled library box: `X.analytic`, and `stableChargeDerivative`
keeps analyticity since `fderiv` of an analytic function is analytic, `AnalyticOnNhd.fderiv`; the
bounded point is analytic on `Y.ordinaryDomain` as a linear combination of `(Y.bounded j).value`), powers
of the coordinates `y.1 0`, `y.1 1`, `y.1 2` (continuous linear projections), and powers of
`1 + stableTheta Y y` and its inverse; on the room `‖stableTheta Y y‖ < 1/2`, so `1 + Θ ≠ 0` and
`AnalyticAt.inv` applies. `stableTheta` is analytic (linear in `y.1`, plus `Y.clock.value y.2` times
`y.1 2`). -/
/-- The charge-`κ` inverse-degree-`d` part of the derived description is analytic on the room.
Source: `07-regular.tex:459–476`. -/
theorem analyticOnNhd_stableValue (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ) :
    AnalyticOnNhd ℂ (stableValue X C word Y κ d) (stableRoom (B := B) Y) := by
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
  have hcoeffAll := stableJetCoefficient_analyticOnNhd (C := C) X word
  have hcoeff : ∀ ℓ ∈ Finset.range (κ + 1),
      AnalyticAt ℂ
        (fun z => stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedPointAt Y z.2)) y := by
    intro ℓ _
    by_cases hℓ : ℓ = 0
    · have hfun : (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          stableTripleJetCoefficient C word X.coefficient κ ℓ d
            (stableBoundedPointAt Y z.2)) =
          (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
            stableJetCoefficient C word X.coefficient κ d
              (stableBoundedPointAt Y z.2)) := by
        funext z
        simp [stableTripleJetCoefficient, hℓ]
      rw [hfun]
      have hcoeffAt : AnalyticAt ℂ
          (stableJetCoefficient C word X.coefficient κ d)
          (stableBoundedPointAt Y y.2) :=
        hcoeffAll κ d (stableBoundedPointAt Y y.2) hy.2.1
      have hcoeffOrdinary : AnalyticAt ℂ
          (fun w : ComplexSpace n =>
            stableJetCoefficient C word X.coefficient κ d (stableBoundedPointAt Y w)) y.2 :=
        hcoeffAt.comp (analyticAt_stableBoundedPointAt Y y.2 hy.1)
      exact hcoeffOrdinary.comp analyticAt_snd
    · have hfun : (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          stableTripleJetCoefficient C word X.coefficient κ ℓ d
            (stableBoundedPointAt Y z.2)) = fun _ => 0 := by
        funext z
        simp [stableTripleJetCoefficient, hℓ]
      rw [hfun]
      exact analyticAt_const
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
