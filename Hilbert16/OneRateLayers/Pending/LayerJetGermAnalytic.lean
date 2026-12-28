import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ComplexPassage
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
/-!
# Analyticity of the extracted coefficient functions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem layerChargeDerivative_analyticOnNhd {S : LayerSpec}
    {U : Set (LayerBoundedPoint S)} (hU : IsOpen U)
    (v : LayerArguments S.left.count S.right.count S.ordinaryDimension)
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

private theorem layerJetCoefficient_analyticOnNhd {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N}
    {Φ : LayerComplexPassage B} (X : LayerChargeDescription Φ)
    {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S) (word : List (Fin a)) :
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

private def complexifyLinearMap {n : ℕ} : Space n →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)

private def layerBoundedArgumentsLinearMap {S : LayerSpec} :
    LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      LayerBoundedPoint S := by
  let Args := LayerArguments S.left.count S.right.count S.ordinaryDimension
  let Tail := Space S.left.count × Space S.right.count × ℝ × Space S.ordinaryDimension
  let TailR := Space S.right.count × ℝ × Space S.ordinaryDimension
  let TailZ := ℝ × Space S.ordinaryDimension
  let tail : Args →L[ℝ] Tail := ContinuousLinearMap.snd ℝ ℝ Tail
  let tailR : Args →L[ℝ] TailR := (ContinuousLinearMap.snd ℝ (Space S.left.count) TailR).comp tail
  let tailZ : Args →L[ℝ] TailZ := (ContinuousLinearMap.snd ℝ (Space S.right.count) TailZ).comp tailR
  let left : Args →L[ℝ] Space S.left.count := ContinuousLinearMap.fst ℝ _ _ |>.comp tail
  let right : Args →L[ℝ] Space S.right.count := ContinuousLinearMap.fst ℝ _ _ |>.comp tailR
  let state : Args →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _ |>.comp tailZ
  let parameters : Args →L[ℝ] Space S.ordinaryDimension := ContinuousLinearMap.snd ℝ _ _ |>.comp tailZ
  exact ContinuousLinearMap.prod (complexifyLinearMap.comp left)
    (ContinuousLinearMap.prod (complexifyLinearMap.comp right)
      (ContinuousLinearMap.prod (Complex.ofRealCLM.comp state)
        (complexifyLinearMap.comp parameters)))

private theorem layerBoundedArguments_eq_linearMap {a : ℕ} {K : ScalarKernel a}
    {S : LayerSpec} (C : LayerCertificate K S) (x : Space a) :
    layerBoundedArguments C x = layerBoundedArgumentsLinearMap (C.layout x) := by
  ext <;> rfl

/- Proof sketch. (1) Each `layerJetCoefficient C word X.coefficient i l j` is complex analytic on the open box `layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)`: induction on `word` from `X.analytic`, using `AnalyticOnNhd.fderiv` (applied to a fixed vector) and closure under sums and constant multiples. (2) `t ↦ layerBoundedArguments C (A.boundedArguments t)` is real analytic at `b` (`A.bounded_analytic` at `b ∈ D.ordinaryDomain`, then the continuous linear `C.layout`, projections and `complexify`). (3) Its value at `b` lies in that box: pick a free point `S₀` (`D.reference_free 0`), so `x₀ = Fin.append b S₀ ∈ D.domain`; `A.admitted` and `C.admitted` bound `e, d, z, η` of `A.arguments x₀` by the certificate radii, `A.bounded_identity` identifies them with the layout of `A.boundedArguments b`, and `hC` gives `C.amplitude ≤ B.amplitude < 2 * B.amplitude` etc. (4) Compose (`AnalyticAt.restrictScalars`, `AnalyticAt.comp`). -/
/-- On a compatible certificate the extracted coefficient functions are analytic at the limiting ordinary point. Source: `07-regular.tex:429–431,568–594`. -/
theorem layerJetGerm_analytic {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (i l j : ℕ) :
    AnalyticAt ℝ (fun t => layerJetCoefficient C word X.coefficient i l j
      (layerBoundedArguments C (A.boundedArguments t))) b := by
  have hcoeff := layerJetCoefficient_analyticOnNhd X C word i l j
  let U := layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)
  let s₀ : Space k := fun q => D.reference 0 (Fin.natAdd n q)
  have hs₀ : s₀ ∈ D.freeDomain := by
    exact D.reference_free 0
  have hxD : Fin.append b s₀ ∈ D.domain := by
    change (fun q => Fin.append b s₀ (Fin.castAdd k q)) ∈ D.ordinaryDomain ∧
      (fun q => Fin.append b s₀ (Fin.natAdd n q)) ∈ D.freeDomain
    simpa using And.intro D.ordinary_contains hs₀
  let x₀ := Fin.append b s₀
  let y₀ := A.arguments x₀
  rcases hL : C.layout y₀ with ⟨q, e, d, z, η⟩
  have hy₀ : y₀ ∈ K.domain := A.admitted x₀ hxD
  have hadm := C.admitted y₀
  rw [hL] at hadm
  obtain ⟨_, he, hd, hz, hη⟩ := hadm.mp hy₀
  have hboundedId : C.layout.symm (0, e, d, z, η) = A.boundedArguments b := by
    have h := A.bounded_identity x₀ hxD
    simpa [x₀, y₀, PrimitiveCertificate.withoutClocks, hL] using h
  have hlayout : C.layout (A.boundedArguments b) = (0, e, d, z, η) := by
    simpa using congrArg C.layout hboundedId.symm
  have hbox : layerBoundedArguments C (A.boundedArguments b) ∈ U := by
    rw [layerBoundedArguments, hlayout]
    change ‖complexify e‖ < 2 * B.amplitude ∧
      ‖complexify d‖ < 2 * B.amplitude ∧
      ‖(z : ℂ) - (S.base.stateCenter : ℂ)‖ < 2 * B.inputRadius ∧
      ‖complexify η - complexify S.base.parameterCenter‖ < 2 * B.parameterRadius
    rw [norm_complexify_layer, norm_complexify_layer]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [complexify_sub_layer, norm_complexify_layer]
    rcases hC with ⟨_, hAmp, hInput, hParameter⟩
    exact ⟨by linarith [B.amplitude_positive], by linarith [B.amplitude_positive],
      by linarith [B.input_positive], by linarith [B.parameter_positive]⟩
  have hbounded : AnalyticAt ℝ A.boundedArguments b :=
    A.bounded_analytic b D.ordinary_contains
  have hlayoutAnalytic : AnalyticAt ℝ (fun t => C.layout (A.boundedArguments t)) b :=
    (C.layout.toContinuousLinearMap.analyticAt _).comp hbounded
  have hargs : AnalyticAt ℝ
      (fun t => layerBoundedArguments C (A.boundedArguments t)) b := by
    have h := (layerBoundedArgumentsLinearMap.analyticAt _).comp hlayoutAnalytic
    simpa only [layerBoundedArguments_eq_linearMap, Function.comp_def] using h
  have hcoeffAt : AnalyticAt ℝ
      (fun w : LayerBoundedPoint S => layerJetCoefficient C word X.coefficient i l j w)
      (layerBoundedArguments C (A.boundedArguments b)) :=
    (hcoeff _ hbox).restrictScalars
  exact AnalyticAt.comp (𝕜 := ℝ)
    (g := fun w : LayerBoundedPoint S => layerJetCoefficient C word X.coefficient i l j w)
    (f := fun t : Space n => layerBoundedArguments C (A.boundedArguments t)) hcoeffAt hargs

end Hilbert16.OneRateLayers
