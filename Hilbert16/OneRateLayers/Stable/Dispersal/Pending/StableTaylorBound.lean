import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.LayerTaylorBound
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueWide
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Taylor coefficients of the stable value after the inverse clock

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

/- Proof sketch. (The clock term of `Θ` in `stableTheta` is `o · y₂`, 07-regular.tex:436–445.) For `lead < j` the arguments `ζ` (index 0, exponent the clock coefficients, first index `lead`) and `Z_i ζ` (index 1, exponent `c - F_i`, first index `lead` since `F_i` vanishes up to `lead` by `F.triangular`) are early, and so is `h₀` (index 2) by `hσ`; so `y.1 0 = y.1 1 = y.1 2 = 0`. Let `r := 1 / (16 * (1 + ∑ l, |stableRatioCoeff A l| + K₀ / stableLeadCoeff A))`. On the polydisc `{y + (v, 0) : ‖v‖ ≤ r}` the second component is fixed and `Θ` changes by at most `1/16` (`hK₀`), so `‖Θ‖ ≤ 7/16 < 1/2`, `‖1 + Θ‖ ≥ 1/2`, `‖y.1 0‖, ‖y.1 1‖, ‖y.1 2‖ ≤ r ≤ 1`; the derived coefficients `stableTripleJetCoefficient C word X.coefficient κ ℓ d` are bounded by `G^(d+1) d!` on the `3/2` box (`exists_stableJetCoefficient_gevrey_wide`). Hence `‖stableValue … κ d‖ ≤ M₁ := (κ + 1) G (A₀ · 2)^κ 2^d` there, and the value is analytic on a neighbourhood (`analyticOnNhd_stableValue_wide`). Cauchy estimates for `iteratedFDeriv ℂ` along the coordinate directions (iterate the one-variable Cauchy estimate as in `complexIndependentJet_bound_of_ball`, `Hilbert16/ExactZeroCharts/ComplexJetCauchy.lean`) give `‖smallTaylorCoeff … y β‖ ≤ M₁ (|β| + 1)^{|β|} / r^{|β|}`. -/

private theorem stableFlagFirstIndex_le_at_nonzero {q : ℕ} (ν : Space q) (i : Fin q)
    (hne : ν i ≠ 0) : flagFirstIndex ν ≤ i.val := by
  classical
  unfold flagFirstIndex
  have hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0 :=
    ⟨i.val, i.isLt, by simpa using hne⟩
  rw [dif_pos hex]
  exact Nat.find_min' hex ⟨i.isLt, by simpa using hne⟩

private theorem stableChargeDerivative_analyticOnNhd_local {U : Set (StableBoundedPoint S)}
    (hU : IsOpen U) (v : StableArguments S.ordinaryDimension)
    (c : ℕ → ℕ → StableBoundedPoint S → ℂ)
    (hc : ∀ k j, AnalyticOnNhd ℂ (c k j) U) (k j : ℕ) :
    AnalyticOnNhd ℂ (stableChargeDerivative v c k j) U := by
  intro w hw
  have hck := hc k j w hw
  have hprevious : AnalyticAt ℂ (fun x =>
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) w := by
    by_cases hj : j = 0
    · simp [hj]
      exact analyticAt_const
    · simp [hj]
      exact (analyticAt_const.mul (hc k (j - 1) w hw)).neg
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

private theorem stableJetCoefficient_analyticOnNhd_local (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) :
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
      exact stableChargeDerivative_analyticOnNhd_local hU (C.layout (Pi.single r 1))
        (stableJetCoefficient C rest X.coefficient) ih i j

private theorem analyticAt_stableTheta_local {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Y.ordinaryDomain) : AnalyticAt ℂ (stableTheta Y) y := by
  have hclockDom : y.2 ∈ Y.clock.domain := by
    change y.2 ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hy
    exact hy.1.2
  have hsmall : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y := analyticAt_fst
  have hratio : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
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

private theorem analyticAt_stableBoundedPointAt_local {A : PrimitiveFlagMap (.stable S C) D}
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

private theorem analyticOnNhd_stableValue_wide_local (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ) :
    AnalyticOnNhd ℂ (stableValue X C word Y κ d) (stableWideRoom (B := B) Y) := by
  intro y hy
  have htheta := analyticAt_stableTheta_local Y y hy.1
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
  have hcoeffAll := stableJetCoefficient_analyticOnNhd_local X C word
  have hcoeff : ∀ ℓ ∈ Finset.range (κ + 1),
      AnalyticAt ℂ
        (fun z => stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedPointAt Y z.2)) y := by
    intro ℓ _
    have hcoeffAt : AnalyticAt ℂ
        (stableTripleJetCoefficient C word X.coefficient κ ℓ d)
        (stableBoundedPointAt Y y.2) := by
      by_cases hℓ : ℓ = 0
      · subst ℓ
        change AnalyticAt ℂ (stableJetCoefficient C word X.coefficient κ d)
          (stableBoundedPointAt Y y.2)
        exact hcoeffAll κ d (stableBoundedPointAt Y y.2) hy.2.1
      · have hzero : stableTripleJetCoefficient C word X.coefficient κ ℓ d =
            fun _ : StableBoundedPoint S => (0 : ℂ) := by
          funext w
          simp [stableTripleJetCoefficient, hℓ]
        rw [hzero]
        exact analyticAt_const
    exact (hcoeffAt.comp (analyticAt_stableBoundedPointAt_local Y y.2 hy.1)).comp
      analyticAt_snd
  have hterm : ∀ ℓ ∈ Finset.range (κ + 1), AnalyticAt ℂ
      (fun z =>
        stableTripleJetCoefficient C word X.coefficient κ ℓ d
            (stableBoundedPointAt Y z.2) *
          z.1 0 ^ (κ - ℓ) *
          ((stableLeadCoeff A : ℂ) * z.1 1 * (1 + stableTheta Y z)) ^ ℓ *
          (z.1 2 * (1 + stableTheta Y z)⁻¹) ^ d) y := by
    intro ℓ hℓ
    have hc := hcoeff ℓ hℓ
    have hbase : AnalyticAt ℂ
        (fun z => (stableLeadCoeff A : ℂ) * z.1 1 *
          (1 + stableTheta Y z)) y :=
      (analyticAt_const.mul hcoord1).mul hunit
    have hden : AnalyticAt ℂ
        (fun z => z.1 2 * (1 + stableTheta Y z)⁻¹) y := hcoord2.mul hinv
    exact ((hc.mul (hcoord0.pow (κ - ℓ))).mul (hbase.pow ℓ)).mul (hden.pow d)
  unfold stableValue
  exact Finset.analyticAt_fun_sum _ fun ℓ hℓ => hterm ℓ hℓ

private def stableSliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem stableSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    stableSliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [stableSliceDirs]

private theorem stableSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (stableSliceDirs (n := n) (i :: w)) = stableSliceDirs w := by
  funext r
  change stableSliceDirs (n := n) (i :: w) r.succ = stableSliceDirs (n := n) w r
  simp [stableSliceDirs]

open Hilbert16.AdditivePrimitives

private theorem isOpen_stableWideRoom_local {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) : IsOpen (stableWideRoom (B := B) Y) := by
  let s : Set ((Fin (m + 3) → ℂ) × ComplexSpace n) := Prod.snd ⁻¹' Y.ordinaryDomain
  have hs : IsOpen s :=
    continuous_snd.isOpen_preimage Y.ordinaryDomain (isOpen_stableChartData_ordinaryDomain Y)
  have hbp : ContinuousOn (fun y => stableBoundedPointAt Y y.2) s := by
    intro y hy
    have hy' : y.2 ∈ Y.ordinaryDomain := hy
    exact ((analyticAt_stableBoundedPointAt_local Y y.2 hy').comp analyticAt_snd).continuousAt.continuousWithinAt
  have htheta : ContinuousOn (stableTheta Y) s := by
    intro y hy
    have hy' : y.2 ∈ Y.ordinaryDomain := hy
    exact (analyticAt_stableTheta_local Y y hy').continuousAt.continuousWithinAt
  have hpair : ContinuousOn (fun y => (stableBoundedPointAt Y y.2, stableTheta Y y)) s :=
    hbp.prodMk htheta
  have htarget : IsOpen
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) ×ˢ
        {z : ℂ | ‖z‖ < 1 / 2}) :=
    (isOpen_stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)).prod
      (isOpen_lt continuous_norm continuous_const)
  exact hpair.isOpen_inter_preimage hs htarget

private theorem stableProfileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {Z : ComplexSpace p}
    (hZ : (Z, c) ∈ room) :
    complexProfileJet word (fun X => v (X, c)) Z =
      iteratedFDeriv ℂ word.length v (Z, c) (stableSliceDirs word) := by
  induction word generalizing Z with
  | nil =>
      simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
      have hopen : IsOpen {X : ComplexSpace p | (X, c) ∈ room} :=
        hroom.preimage (Continuous.prodMk continuous_id continuous_const)
      have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (Z, c) :=
        (hv (Z, c) hZ).contDiffAt
      have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (Z, c) :=
        hAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
      have hev : complexProfileJet rest (fun X => v (X, c)) =ᶠ[𝓝 Z]
          fun X => iteratedFDeriv ℂ rest.length v (X, c) (stableSliceDirs rest) := by
        filter_upwards [hopen.mem_nhds hZ] with X hX
        exact ih hX
      rw [complexProfileJet_cons, coordDeriv, hev.fderiv_eq]
      let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
        fun y => iteratedFDeriv ℂ rest.length v y (stableSliceDirs rest)
      have hg : DifferentiableAt ℂ g (Z, c) :=
        hdiff.continuousMultilinear_apply_const (stableSliceDirs rest)
      have hincl : DifferentiableAt ℂ (fun X : ComplexSpace p => (X, c)) Z := by
        have heq : (fun X : ComplexSpace p => (X, c)) =
            fun X => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) X +
              ((0 : ComplexSpace p), c) := by
          funext X
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq]
        exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
          (differentiableAt_const _)
      have hmap : fderiv ℂ (fun X : ComplexSpace p => (X, c)) Z =
          ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
        have heq : (fun X : ComplexSpace p => (X, c)) =
            fun X => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) X +
              ((0 : ComplexSpace p), c) := by
          funext X
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq, fderiv_add_const]
        exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
      have hchain : fderiv ℂ (fun X => g (X, c)) Z (Pi.single i (1 : ℂ)) =
          fderiv ℂ g (Z, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
        have hcomp := fderiv_comp (x := Z) hg hincl
        rw [show (fun X => g (X, c)) = g ∘ fun X => (X, c) by rfl, hcomp]
        simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
      have hsucc :=
        hdiff.iteratedFDeriv_succ_apply_left' (m := stableSliceDirs (i :: rest))
      rw [stableSliceDirs_cons_zero, stableSliceDirs_cons_tail] at hsucc
      dsimp only [g] at hchain
      rw [hchain]
      exact hsucc.symm

private theorem smallTaylorCoeff_eq_slice_jet_local {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun Z => v (Z, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := stableProfileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β)
    (hyeta.symm ▸ hy)
  unfold stableSliceDirs at h
  rw [← h]
private theorem stableTheta_sub_norm_le_local {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (w : ComplexSpace n)
    (x₀ x₁ : Fin (m + 3) → ℂ) {r K₀ : ℝ}
    (hclock : ‖Y.clock.value w‖ ≤ K₀) (hK₀ : 0 ≤ K₀)
    (hcoord : ∀ t, ‖x₁ t - x₀ t‖ ≤ r) :
    ‖stableTheta Y (x₁, w) - stableTheta Y (x₀, w)‖ ≤
      ((∑ l : Fin m, |stableRatioCoeff A l|) + K₀) * r := by
  have hsum : ‖∑ l : Fin m,
      (stableRatioCoeff A l : ℂ) * (x₁ (stableRatioIndex l) - x₀ (stableRatioIndex l))‖ ≤
      (∑ l : Fin m, |stableRatioCoeff A l|) * r := by
    calc
      _ ≤ ∑ l : Fin m,
          ‖(stableRatioCoeff A l : ℂ) *
            (x₁ (stableRatioIndex l) - x₀ (stableRatioIndex l))‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |stableRatioCoeff A l| * r := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hcoord (stableRatioIndex l)) (abs_nonneg _)
      _ = (∑ l : Fin m, |stableRatioCoeff A l|) * r := by rw [Finset.sum_mul]
  have hclockTerm :
      ‖(Y.clock.value w) * (x₁ 2 - x₀ 2)‖ ≤ K₀ * r := by
    rw [norm_mul]
    exact mul_le_mul hclock (hcoord 2) (norm_nonneg _) hK₀
  have hdiff : stableTheta Y (x₁, w) - stableTheta Y (x₀, w) =
      (∑ l : Fin m,
        (stableRatioCoeff A l : ℂ) *
          (x₁ (stableRatioIndex l) - x₀ (stableRatioIndex l))) +
        (Y.clock.value w) * (x₁ 2 - x₀ 2) := by
    simp only [stableTheta]
    rw [show
      (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * x₁ (stableRatioIndex l) +
          Y.clock.value w * x₁ 2) -
        (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * x₀ (stableRatioIndex l) +
          Y.clock.value w * x₀ 2) =
        ((∑ l : Fin m, (stableRatioCoeff A l : ℂ) * x₁ (stableRatioIndex l)) -
          (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * x₀ (stableRatioIndex l))) +
          (Y.clock.value w * x₁ 2 -
            Y.clock.value w * x₀ 2) by ring]
    rw [← Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro l _
      rw [mul_sub]
    · rw [mul_sub]
  rw [hdiff]
  calc
    _ ≤ ‖∑ l : Fin m,
          (stableRatioCoeff A l : ℂ) *
            (x₁ (stableRatioIndex l) - x₀ (stableRatioIndex l))‖ +
        ‖(Y.clock.value w) * (x₁ 2 - x₀ 2)‖ := norm_add_le _ _
    _ ≤ (∑ l : Fin m, |stableRatioCoeff A l|) * r + K₀ * r := add_le_add hsum hclockTerm
    _ = ((∑ l : Fin m, |stableRatioCoeff A l|) + K₀) * r := by ring

/-- After the leading node and the first index of the inverse leading clock, the Taylor coefficients of the stable value at points with the early arguments at zero, bounded arguments in the `3/2` box and `|Θ| ≤ 3/8` are bounded. Source: `07-regular.tex:459–509,528–557`. -/
theorem stableValue_smallTaylorCoeff_bound (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d j : ℕ)
    (hl : (stableLeadNode A).val < j) (hσ : stableInverseIndex A < j) (β : Fin (m + 3) → ℕ) {K₀ : ℝ}
    (hK₀ : ∀ w ∈ Y.ordinaryDomain, ‖Y.clock.value w‖ ≤ K₀) :
    ∃ M : ℝ, ∀ y : (Fin (m + 3) → ℂ) × ComplexSpace n, y.2 ∈ Y.ordinaryDomain →
      stableBoundedPointAt Y y.2 ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
      (∀ t, (stablePresentation X C word Y 0 0).Early j t → y.1 t = 0) → ‖stableTheta Y y‖ ≤ 3 / 8 →
      ‖smallTaylorCoeff (stableValue X C word Y κ d) y β‖ ≤ M := by
  classical
  let coeffBox : Set (StableBoundedPoint S) :=
    Metric.closedBall (0 : ℂ) (3 / 2 * B.inputRadius) ×ˢ
      Metric.closedBall (complexify S.parameterCenter) (3 / 2 * B.parameterRadius)
  have hcoeffBoxCompact : IsCompact coeffBox := by
    dsimp [coeffBox]
    exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcoeffBox_subset : coeffBox ⊆
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
    intro w hw
    rcases hw with ⟨hw₁, hw₂⟩
    have h₁ : ‖w.1‖ ≤ 3 / 2 * B.inputRadius := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw₁
    have h₂ : ‖w.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * B.parameterRadius := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw₂
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt h₁ (by nlinarith [B.input_positive])
    · exact lt_of_le_of_lt h₂ (by nlinarith [B.parameter_positive])
  have hjetAnalytic := stableJetCoefficient_analyticOnNhd_local X C word κ d
  have hjetContinuous : ContinuousOn
      (stableJetCoefficient C word X.coefficient κ d) coeffBox := by
    intro w hw
    exact (hjetAnalytic w (hcoeffBox_subset hw)).continuousAt.continuousWithinAt
  obtain ⟨Mraw, hMraw⟩ := hcoeffBoxCompact.exists_bound_of_continuousOn hjetContinuous
  let Ccoef : ℝ := max Mraw 0
  have hCcoef : 0 ≤ Ccoef := le_max_right _ _
  have hcoeffBound : ∀ w ∈ stableBoundedBox S
      (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius), ∀ ℓ,
      ‖stableTripleJetCoefficient C word X.coefficient κ ℓ d w‖ ≤ Ccoef := by
    intro w hw ℓ
    have hwBox : w ∈ coeffBox := by
      refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
      · simpa [dist_eq_norm] using hw.1.le
      · simpa [dist_eq_norm] using hw.2.le
    by_cases hℓ : ℓ = 0
    · simp [stableTripleJetCoefficient, hℓ]
      exact (hMraw w hwBox).trans (le_max_left _ _)
    · simp [stableTripleJetCoefficient, hℓ]
      exact le_max_right _ _
  let S₀ : ℝ := (∑ l : Fin m, |stableRatioCoeff A l|) + |K₀|
  let ρ : ℝ := 1 / (16 * (1 + S₀))
  have hA₀ : 0 < stableLeadCoeff A := stableLeadCoeff_pos A
  have hS₀ : 0 ≤ S₀ := by
    dsimp [S₀]
    positivity
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρ_le_one : ρ ≤ 1 := by
    dsimp [ρ]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hS₀]
  have hden : 0 < 16 * (1 + S₀) := by positivity
  have hS₀ρ : S₀ * ρ < 1 / 16 := by
    dsimp [ρ]
    rw [mul_one_div, div_lt_iff₀ hden]
    nlinarith [hS₀]
  let valueBound : ℝ := (κ + 1 : ℝ) * Ccoef *
    (1 + 2 * stableLeadCoeff A) ^ κ * 2 ^ d
  have hvalueBound : 0 ≤ valueBound := by
    dsimp [valueBound]
    positivity
  let M : ℝ := valueBound * ρ⁻¹ ^ (∑ t, β t)
  refine ⟨M, ?_⟩
  intro y hyOrd hyBox hearly htheta
  change ∀ t : Fin (m + 3),
      flagFirstIndex (stableExponent A t) < j → y.1 t = 0 at hearly
  have hyBox2 : stableBoundedPointAt Y y.2 ∈
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
    change ‖(stableBoundedPointAt Y y.2).1‖ < 2 * B.inputRadius ∧
      ‖(stableBoundedPointAt Y y.2).2 - complexify S.parameterCenter‖ <
        2 * B.parameterRadius
    exact ⟨lt_of_lt_of_le hyBox.1 (by nlinarith [B.input_positive]),
      lt_of_lt_of_le hyBox.2 (by nlinarith [B.parameter_positive])⟩
  have hprimary_ne : (stablePrimary A).coefficient (stableLeadNode A) ≠ 0 := by
    exact (stableLeadCoeff_pos A).ne'
  have hfirst0 : flagFirstIndex ((stablePrimary A).coefficient) ≤
      (stableLeadNode A).val :=
    stableFlagFirstIndex_le_at_nonzero _ _ hprimary_ne
  have hsub_ne :
      ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A))
          (stableLeadNode A) ≠ 0 := by
    have hEq :
        ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A))
            (stableLeadNode A) = (stablePrimary A).coefficient (stableLeadNode A) := by
      simp [Pi.sub_apply, F.triangular (stableLeadNode A) (stableLeadNode A) le_rfl]
    rw [hEq]
    exact hprimary_ne
  have hfirst1 : flagFirstIndex
      ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) ≤
        (stableLeadNode A).val :=
    stableFlagFirstIndex_le_at_nonzero _ _ hsub_ne
  have hEarly0 : flagFirstIndex (stableExponent A (0 : Fin (m + 3))) < j := by
    simpa [stableExponent] using lt_of_le_of_lt hfirst0 hl
  have hEarly1 : flagFirstIndex (stableExponent A (1 : Fin (m + 3))) < j := by
    simpa [stableExponent] using lt_of_le_of_lt hfirst1 hl
  let t₂ : Fin (m + 3) := ⟨2, by omega⟩
  have hExp2 : stableExponent A t₂ = F.coefficient (stableLeadNode A) := by
    simp [stableExponent, t₂]
  have hEarly2 : flagFirstIndex (stableExponent A t₂) < j := by
    rw [hExp2]
    simpa [stableInverseIndex] using hσ
  have hy₀ : y.1 0 = 0 := hearly (0 : Fin (m + 3)) hEarly0
  have hy₁ : y.1 1 = 0 := hearly (1 : Fin (m + 3)) hEarly1
  have hy₂ : y.1 2 = 0 := by
    have ht₂ : t₂ = (2 : Fin (m + 3)) := by
      apply Fin.ext
      change 2 = 2 % (m + 3)
      exact (Nat.mod_eq_of_lt (by omega : 2 < m + 3)).symm
    rw [← ht₂]
    exact hearly t₂ hEarly2
  have hK₀_nonneg : 0 ≤ K₀ := by
    have h := hK₀ y.2 hyOrd
    exact (norm_nonneg _).trans h
  have hclockAbs : ‖Y.clock.value y.2‖ ≤ |K₀| := by
    rw [abs_of_nonneg hK₀_nonneg]
    exact hK₀ y.2 hyOrd
  have hThetaMove : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) →
      ‖stableTheta Y (z, y.2) - stableTheta Y y‖ ≤ S₀ * ρ := by
    intro z hz
    have h := stableTheta_sub_norm_le_local Y y.2 y.1 z
      (r := ρ) (K₀ := |K₀|) hclockAbs (abs_nonneg K₀) hz
    simpa [S₀] using h
  have hCoordNorm0 : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) → ‖z 0‖ ≤ ρ := by
    intro z hz
    calc
      ‖z 0‖ = ‖z 0 - y.1 0‖ := by rw [hy₀]; simp
      _ ≤ ρ := hz 0
  have hCoordNorm1 : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) → ‖z 1‖ ≤ ρ := by
    intro z hz
    calc
      ‖z 1‖ = ‖z 1 - y.1 1‖ := by rw [hy₁]; simp
      _ ≤ ρ := hz 1
  have hCoordNorm2 : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) → ‖z 2‖ ≤ ρ := by
    intro z hz
    calc
      ‖z 2‖ = ‖z 2 - y.1 2‖ := by rw [hy₂]; simp
      _ ≤ ρ := hz 2
  have hnearWide : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) →
      (z, y.2) ∈ stableWideRoom (B := B) Y := by
    intro z hz
    have hthetaMove := hThetaMove z hz
    have hthetaZ : ‖stableTheta Y (z, y.2)‖ < 1 / 2 := by
      have hle : ‖stableTheta Y (z, y.2)‖ ≤ S₀ * ρ + 3 / 8 := by
        calc
          ‖stableTheta Y (z, y.2)‖ =
              ‖(stableTheta Y (z, y.2) - stableTheta Y y) + stableTheta Y y‖ := by
                congr 1
                ring
          _ ≤ ‖stableTheta Y (z, y.2) - stableTheta Y y‖ +
              ‖stableTheta Y y‖ := norm_add_le _ _
          _ ≤ S₀ * ρ + 3 / 8 := add_le_add hthetaMove htheta
      linarith [hS₀ρ]
    exact ⟨hyOrd, hyBox2, hthetaZ⟩
  have hvalueAt : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) →
      ‖stableValue X C word Y κ d (z, y.2)‖ ≤ valueBound := by
    intro z hz
    have hwide := hnearWide z hz
    have hthetaZ := hwide.2.2
    have hthetaNorm : ‖stableTheta Y (z, y.2)‖ ≤ 1 / 2 := hthetaZ.le
    have hunitUpper : ‖1 + stableTheta Y (z, y.2)‖ ≤ 2 := by
      calc
        ‖1 + stableTheta Y (z, y.2)‖ ≤ 1 + ‖stableTheta Y (z, y.2)‖ := by
          simpa using (norm_add_le (1 : ℂ) (stableTheta Y (z, y.2)))
        _ ≤ 1 + 1 / 2 := by linarith [hthetaNorm]
        _ ≤ 2 := by norm_num
    have hunitLower : 1 / 2 ≤ ‖1 + stableTheta Y (z, y.2)‖ := by
      have hunitSplit : (1 : ℂ) =
          (1 + stableTheta Y (z, y.2)) - stableTheta Y (z, y.2) := by ring
      have hnormSplit : ‖(1 : ℂ)‖ =
          ‖(1 + stableTheta Y (z, y.2)) - stableTheta Y (z, y.2)‖ :=
        congrArg norm hunitSplit
      have htriangle : (1 : ℝ) ≤
          ‖1 + stableTheta Y (z, y.2)‖ + ‖stableTheta Y (z, y.2)‖ := by
        calc
          1 = ‖(1 : ℂ)‖ := by simp
          _ = ‖(1 + stableTheta Y (z, y.2)) - stableTheta Y (z, y.2)‖ := hnormSplit
          _ ≤ ‖1 + stableTheta Y (z, y.2)‖ + ‖stableTheta Y (z, y.2)‖ :=
            norm_sub_le _ _
      linarith
    have hunitNe : 1 + stableTheta Y (z, y.2) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hunitLower)
    have hinvNorm : ‖(1 + stableTheta Y (z, y.2))⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hrecip := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hunitLower
      simpa using hrecip
    have hnorm0 : ‖z 0‖ ≤ 1 := (hCoordNorm0 z hz).trans hρ_le_one
    have hnorm1 : ‖z 1‖ ≤ 1 := (hCoordNorm1 z hz).trans hρ_le_one
    have hnorm2 : ‖z 2‖ ≤ 1 := (hCoordNorm2 z hz).trans hρ_le_one
    have hbaseNorm :
        ‖(stableLeadCoeff A : ℂ) * z 1 * (1 + stableTheta Y (z, y.2))‖ ≤
          1 + 2 * stableLeadCoeff A := by
      calc
        _ = stableLeadCoeff A * ‖z 1‖ *
            ‖1 + stableTheta Y (z, y.2)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA₀]
        _ ≤ stableLeadCoeff A * 1 * 2 := by
          gcongr
        _ ≤ 1 + 2 * stableLeadCoeff A := by nlinarith [hA₀]
    have hdenNorm :
        ‖z 2 * (1 + stableTheta Y (z, y.2))⁻¹‖ ≤ 2 := by
      calc
        _ = ‖z 2‖ * ‖(1 + stableTheta Y (z, y.2))⁻¹‖ := norm_mul _ _
        _ ≤ 1 * 2 := mul_le_mul hnorm2 hinvNorm (norm_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    have hbaseOne : 1 ≤ 1 + 2 * stableLeadCoeff A := by nlinarith [hA₀]
    have hcoef : ∀ ℓ, ℓ ∈ Finset.range (κ + 1) →
        ‖stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedPointAt Y y.2)‖ ≤ Ccoef := by
      intro ℓ hℓ
      exact hcoeffBound (stableBoundedPointAt Y y.2) hyBox ℓ
    have hterm : ∀ ℓ, ℓ ∈ Finset.range (κ + 1) →
        ‖stableTripleJetCoefficient C word X.coefficient κ ℓ d
            (stableBoundedPointAt Y y.2) * z 0 ^ (κ - ℓ) *
          ((stableLeadCoeff A : ℂ) * z 1 * (1 + stableTheta Y (z, y.2)) : ℂ) ^ ℓ *
          (z 2 * (1 + stableTheta Y (z, y.2))⁻¹) ^ d‖ ≤
        Ccoef * (1 + 2 * stableLeadCoeff A) ^ κ * 2 ^ d := by
      intro ℓ hℓ
      have hpow0 : ‖z 0 ^ (κ - ℓ)‖ ≤ 1 := by
        rw [norm_pow]
        calc
          ‖z 0‖ ^ (κ - ℓ) ≤ 1 ^ (κ - ℓ) :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm0 _
          _ = 1 := by simp
      have hpowBase :
          ‖((stableLeadCoeff A : ℂ) * z 1 *
            (1 + stableTheta Y (z, y.2))) ^ ℓ‖ ≤
            (1 + 2 * stableLeadCoeff A) ^ κ := by
        rw [norm_pow]
        calc
          ‖(stableLeadCoeff A : ℂ) * z 1 *
              (1 + stableTheta Y (z, y.2))‖ ^ ℓ ≤
            (1 + 2 * stableLeadCoeff A) ^ ℓ :=
              pow_le_pow_left₀ (norm_nonneg _) hbaseNorm _
          _ ≤ (1 + 2 * stableLeadCoeff A) ^ κ :=
            pow_le_pow_right₀ hbaseOne (Nat.le_of_lt_succ (Finset.mem_range.mp hℓ))
      have hpowDen :
          ‖(z 2 * (1 + stableTheta Y (z, y.2))⁻¹) ^ d‖ ≤ 2 ^ d := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hdenNorm _
      calc
        _ = ‖stableTripleJetCoefficient C word X.coefficient κ ℓ d
              (stableBoundedPointAt Y y.2)‖ * ‖z 0 ^ (κ - ℓ)‖ *
            ‖((stableLeadCoeff A : ℂ) * z 1 *
              (1 + stableTheta Y (z, y.2))) ^ ℓ‖ *
            ‖(z 2 * (1 + stableTheta Y (z, y.2))⁻¹) ^ d‖ := by
          repeat rw [norm_mul]
        _ ≤ Ccoef * 1 * (1 + 2 * stableLeadCoeff A) ^ κ * 2 ^ d := by
          gcongr
          exact hcoef ℓ hℓ
        _ = Ccoef * (1 + 2 * stableLeadCoeff A) ^ κ * 2 ^ d := by ring
    have hvalue : ‖stableValue X C word Y κ d (z, y.2)‖ ≤ valueBound := by
      unfold stableValue
      calc
        _ ≤ ∑ ℓ ∈ Finset.range (κ + 1),
              ‖stableTripleJetCoefficient C word X.coefficient κ ℓ d
                  (stableBoundedPointAt Y y.2) * z 0 ^ (κ - ℓ) *
                ((stableLeadCoeff A : ℂ) * z 1 *
                  (1 + stableTheta Y (z, y.2))) ^ ℓ *
                (z 2 * (1 + stableTheta Y (z, y.2))⁻¹) ^ d‖ := norm_sum_le _ _
        _ ≤ ∑ ℓ ∈ Finset.range (κ + 1),
              Ccoef * (1 + 2 * stableLeadCoeff A) ^ κ * 2 ^ d :=
          Finset.sum_le_sum fun ℓ hℓ => hterm ℓ hℓ
        _ = valueBound := by simp [valueBound, Finset.sum_const, mul_assoc]
    exact hvalue
  let g : ComplexSpace (m + 3) → ℂ := fun z =>
    stableValue X C word Y κ d (z, y.2)
  let U : Set (ComplexSpace (m + 3)) :=
    {z | (z, y.2) ∈ stableWideRoom (B := B) Y}
  have hg : AnalyticOnNhd ℂ g U := by
    intro z hz
    have hAt := analyticOnNhd_stableValue_wide_local X C word Y κ d (z, y.2) hz
    exact hAt.comp₂ analyticAt_id analyticAt_const
  have hU : ∀ z : ComplexSpace (m + 3),
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) → z ∈ U := by
    intro z hz
    exact hnearWide z hz
  have hM : ∀ z : ComplexSpace (m + 3),
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) → ‖g z‖ ≤ valueBound := by
    intro z hz
    exact hvalueAt z hz
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (f := g) (U := U) (c := y.1) (r := fun _ : Fin (m + 3) => ρ)
    hg (fun _ => hρ) hU (M := valueBound) hM β
  have hthetaWide : ‖stableTheta Y y‖ < 1 / 2 := by linarith [htheta]
  have hslice := smallTaylorCoeff_eq_slice_jet_local
    (isOpen_stableWideRoom_local Y) (analyticOnNhd_stableValue_wide_local X C word Y κ d)
    (show y ∈ stableWideRoom (B := B) Y from ⟨hyOrd, hyBox2, hthetaWide⟩) β
  have hjet' :
      ‖complexProfileJet (multiIndexList β) (fun z =>
          stableValue X C word Y κ d (z, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ)‖ ≤
        valueBound * ∏ t : Fin (m + 3), ρ⁻¹ ^ β t := by
    simpa [g, multiIndexList] using hjet
  have hprod : ∏ t : Fin (m + 3), ρ⁻¹ ^ β t =
      ρ⁻¹ ^ (∑ t, β t) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hslice]
  calc
    _ ≤ valueBound * ∏ t : Fin (m + 3), ρ⁻¹ ^ β t := hjet'
    _ = M := by
      calc
        _ = valueBound * ρ⁻¹ ^ (∑ t, β t) :=
          congrArg (fun x : ℝ => valueBound * x) hprod
        _ = M := rfl

end Hilbert16.OneRateLayers
