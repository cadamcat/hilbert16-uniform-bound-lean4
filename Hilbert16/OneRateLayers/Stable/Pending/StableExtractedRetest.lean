import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ComplexPassage
import Hilbert16.OneRateLayers.ExtractedDescent
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.PrimaryFormalPositive
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.OneRateLayers.Pending.RetestAdd
import Hilbert16.OneRateLayers.Pending.RetestBoundedArguments
import Hilbert16.OneRateLayers.Pending.RetestInverse
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.Pending.RetestTriple
import Hilbert16.OneRateLayers.RetestGerm
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem stable_clock_primary {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    {C : StableCertificate K S} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.stable S C) D) :
    ∃ r, A.clockExpression 0 = .primary r := by
  have hprimary : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  cases hclock : A.clockExpression 0 with
  | primary r => exact ⟨r, rfl⟩
  | ordinary value => simp only [hclock, ClockExpression.IsPrimary] at hprimary

private theorem stableChargeDerivative_analyticOnNhd {S : StableSpec}
    {U : Set (StableBoundedPoint S)} (hU : IsOpen U)
    (v : StableArguments S.ordinaryDimension)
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
        (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) w := by
    exact (analyticAt_const.mul hck).add hprevious
  have hderiv : AnalyticAt ℂ (fun x =>
      fderiv ℂ (c k j) x (stableBoundedDirection v)) w := by
    exact ((ContinuousLinearMap.apply ℂ ℂ (stableBoundedDirection v)).analyticAt _).comp
      ((hc k j).fderiv_of_isOpen hU w hw)
  change AnalyticAt ℂ (fun x =>
    (v.1 : ℂ) * (-(k : ℂ) * c k j x +
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) +
      fderiv ℂ (c k j) x (stableBoundedDirection v)) w
  exact (analyticAt_const.mul hsum).add hderiv

private theorem stableJetCoefficient_analyticOnNhd {S : StableSpec}
    {N : StableFormalNormalization S} {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a}
    (C : StableCertificate K S) (word : List (Fin a)) :
    ∀ i j, AnalyticOnNhd ℂ (stableJetCoefficient C word X.coefficient i j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  let U := stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
  have hU : IsOpen U :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const)
  induction word with
  | nil =>
      intro i j
      exact X.analytic i j
  | cons r rest ih =>
      intro i j
      exact stableChargeDerivative_analyticOnNhd hU (C.layout (Pi.single r 1))
        (stableJetCoefficient C rest X.coefficient) ih i j

private def stableComplexifyLinearMap {n : ℕ} : Space n →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)

private def stableBoundedArgumentsLinearMap {S : StableSpec} :
    StableArguments S.ordinaryDimension →L[ℝ] StableBoundedPoint S := by
  let Args := StableArguments S.ordinaryDimension
  let Tail := ℝ × Space S.ordinaryDimension
  let tail : Args →L[ℝ] Tail := ContinuousLinearMap.snd ℝ ℝ Tail
  let state : Args →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Space S.ordinaryDimension) |>.comp tail
  let parameters : Args →L[ℝ] Space S.ordinaryDimension :=
    ContinuousLinearMap.snd ℝ ℝ (Space S.ordinaryDimension) |>.comp tail
  exact ContinuousLinearMap.prod (Complex.ofRealCLM.comp state)
    (stableComplexifyLinearMap.comp parameters)

private theorem stableBoundedArguments_eq_linearMap {a : ℕ} {K : ScalarKernel a}
    {S : StableSpec} (C : StableCertificate K S) (x : Space a) :
    stableBoundedArguments C x = stableBoundedArgumentsLinearMap (C.layout x) := by
  ext <;> rfl

private theorem stableJetGerm_analytic {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B} (X : StableChargeDescription Φ)
    {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S) (hC : B.Compatible C)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (i j : ℕ) :
    AnalyticAt ℝ (fun t => stableJetCoefficient C word X.coefficient i j
      (stableBoundedArguments C (A.boundedArguments t))) b := by
  have hcoeff := stableJetCoefficient_analyticOnNhd X C word i j
  let U := stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
  let s₀ : Space k := fun q => D.reference 0 (Fin.natAdd n q)
  have hs₀ : s₀ ∈ D.freeDomain := by
    exact D.reference_free 0
  have hxD : Fin.append b s₀ ∈ D.domain := by
    change (fun q => Fin.append b s₀ (Fin.castAdd k q)) ∈ D.ordinaryDomain ∧
      (fun q => Fin.append b s₀ (Fin.natAdd n q)) ∈ D.freeDomain
    simpa using And.intro D.ordinary_contains hs₀
  let x₀ := Fin.append b s₀
  let y₀ := A.arguments x₀
  rcases hL : C.layout y₀ with ⟨q, v, η⟩
  have hy₀ : y₀ ∈ K.domain := A.admitted x₀ hxD
  have hadm := C.admitted y₀
  rw [hL] at hadm
  obtain ⟨_, hv, hη⟩ := hadm.mp hy₀
  have hboundedId : C.layout.symm (0, v, η) = A.boundedArguments b := by
    have h := A.bounded_identity x₀ hxD
    simpa [x₀, y₀, PrimitiveCertificate.withoutClocks, hL] using h
  have hlayout : C.layout (A.boundedArguments b) = (0, v, η) := by
    simpa using congrArg C.layout hboundedId.symm
  have hbox : stableBoundedArguments C (A.boundedArguments b) ∈ U := by
    rw [stableBoundedArguments, hlayout]
    change ‖(v : ℂ)‖ < 2 * B.inputRadius ∧
      ‖complexify η - complexify S.parameterCenter‖ < 2 * B.parameterRadius
    rw [Complex.norm_real, Real.norm_eq_abs, complexify_sub_layer, norm_complexify_layer]
    rcases hC with ⟨_, hAmp, hParameter⟩
    exact ⟨by linarith [B.input_positive], by linarith [B.parameter_positive]⟩
  have hbounded : AnalyticAt ℝ A.boundedArguments b :=
    A.bounded_analytic b D.ordinary_contains
  have hlayoutAnalytic : AnalyticAt ℝ (fun t => C.layout (A.boundedArguments t)) b :=
    (C.layout.toContinuousLinearMap.analyticAt _).comp hbounded
  have hargs : AnalyticAt ℝ
      (fun t => stableBoundedArguments C (A.boundedArguments t)) b := by
    have h := (stableBoundedArgumentsLinearMap.analyticAt _).comp hlayoutAnalytic
    simpa only [stableBoundedArguments_eq_linearMap, Function.comp_def] using h
  have hcoeffAt : AnalyticAt ℝ
      (fun w : StableBoundedPoint S => stableJetCoefficient C word X.coefficient i j w)
      (stableBoundedArguments C (A.boundedArguments b)) :=
    (hcoeff _ hbox).restrictScalars
  exact AnalyticAt.comp (𝕜 := ℝ)
    (g := fun w : StableBoundedPoint S => stableJetCoefficient C word X.coefficient i j w)
    (f := fun t : Space n => stableBoundedArguments C (A.boundedArguments t)) hcoeffAt hargs

/- Proof sketch (`07-regular.tex:643–679`). Mirror `layerExtracted_retest` (OneRateLayers/ExtractedDescent.lean:130) line
by line with `l = 0`: the stable clock is primary (`A.large_clock_regime.1`, as `layer_clock_primary`), so
`primary_formal_positive` and `primary_formalClock_unit` give the positive arrays `ζ`, `Q` and the unit inverse clock;
`retestTransport_tripleSubstitution` moves the transport inside the triple series; the coefficient germs transport by
`retestTransport_flagConstant` through `RetestCoordinates.germ_invariance` (the bounded arguments of the retested
substitution, as `RetestBoundedArguments`), and the clock arrays by the same lemmas as in the layer proof. The
coefficients with `l ≠ 0` are `0` on both sides. Germ analyticity of `fun t => stableJetCoefficient … (stableBoundedArguments
C (A.boundedArguments t))` at `b`: as `LayerJetGermAnalytic` (coefficients analytic on the doubled box by `X.analytic`,
compatible certificates keep the bounded arguments in the box). -/
/-- Coefficient descent of the stable extraction: the finite Taylor transport along a retest of the old extracted array
is the new extracted array, on both lateral sides. Source: `07-regular.tex:643–679`. -/
theorem stableExtracted_retest {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S)
    (hC : B.Compatible C) {m n k m' n' k' : ℕ} {F : FlagSignature m k}
    {F' : FlagSignature m' k'} {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b}
    {D' : RealFlagCoordinates F' n' b'} {A : PrimitiveFlagMap (.stable S C) D}
    {A' : PrimitiveFlagMap (.stable S C) D'} (Rt : PrimitiveRetest A A') (word : List (Fin a))
    (sign : Bool) :
    retestTransport Rt.toRetestCoordinates sign (stableExtractedArray X C A word sign) =
      stableExtractedArray X C A' word sign := by
  obtain ⟨r, hr⟩ := stable_clock_primary A
  obtain ⟨r', hr'⟩ := stable_clock_primary A'
  obtain ⟨hζ, hQ⟩ := primary_formal_positive A 0 hr
  obtain ⟨hu, hy⟩ := primary_formalClock_unit A 0 hr
  simp only [stableExtractedArray]
  rw [retestTransport_tripleSubstitution _ sign
      (fun i l j => if l = 0 then ordinaryGermAt b (fun t =>
        stableJetCoefficient C word X.coefficient i j
          (stableBoundedArguments C (A.boundedArguments t))) else 0)
      (fun i l j => if l = 0 then ordinaryGermAt b' (fun t =>
        stableJetCoefficient C word X.coefficient i j
          (stableBoundedArguments C (A'.boundedArguments t))) else 0)
      _ _ _ hζ hQ hy ?_,
    retestTransport_mul, retestTransport_formalClock Rt sign 0 hr hr',
    retestTransport_formalDecay Rt sign 0 hr hr', retestTransport_ringInverse _ sign _ hu,
    retestTransport_formalClock Rt sign 0 hr hr']
  intro i l j
  by_cases hl : l = 0
  · have hga := stableJetGerm_analytic X C hC A word i j
    have hga' := stableJetGerm_analytic X C hC A' word i j
    simpa only [if_pos hl, flagConstant] using
      (retestTransport_flagConstant Rt.toRetestCoordinates sign hga hga'
        (fun x hx => by rw [retest_boundedArguments Rt x hx]))
  · have hz : retestTransport Rt.toRetestCoordinates sign (0 : FlagArray m n b) = 0 := by
      have h := retestTransport_add Rt.toRetestCoordinates sign (0 : FlagArray m n b) 0
      rw [add_zero] at h
      simpa using h.symm
    simpa only [if_neg hl, map_zero] using hz

end Hilbert16.OneRateLayers
